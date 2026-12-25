#!/bin/sh
# Runs the oracle on requests.jsonl and diffs its output against expected.jsonl,
# then checks the ok responses against check_sound.py's independent, exact-
# rational soundness check, and `ping`'s list against the served ops
# (check_ops.py). The requests run in `SHARDS` oracles at once (default: 4, or
# the cores available if fewer), line i in shard i mod SHARDS; no request depends
# on another. `lake exe oracle` by default; override with
# ORACLE="cmd", e.g. the interpreter:
#   ORACLE="lake env lean --run src/CORALean/Examples/Oracle.lean" \
#     sh experiments/oracle/selftest.sh
# and the unsound oracle, whose fixtures are the -unsound files:
#   UNSOUND=1 ORACLE=.lake/build/bin/oracle-unsound REQ=experiments/oracle/requests-unsound.jsonl \
#     EXPECTED=experiments/oracle/expected-unsound.jsonl sh experiments/oracle/selftest.sh

set -eu

cd "$(dirname "$0")/../.."

ORACLE="${ORACLE:-.lake/build/bin/oracle}"
REQ="${REQ:-experiments/oracle/requests.jsonl}"
EXPECTED="${EXPECTED:-experiments/oracle/expected.jsonl}"
actual=$(mktemp)
shards=$(mktemp -d)
expected_norm=$(mktemp)
actual_norm=$(mktemp)
trap 'rm -rf "$actual" "$expected_norm" "$actual_norm" "$shards"' EXIT INT TERM

# the cores of the machine, or of the cgroup's quota if that is less
cores=$(nproc)
if [ -r /sys/fs/cgroup/cpu.max ]; then
  read -r quota period < /sys/fs/cgroup/cpu.max
  if [ "$quota" != max ] && [ $((quota / period)) -lt "$cores" ]; then cores=$((quota / period)); fi
fi
if [ "$cores" -gt 4 ]; then cores=4; fi
if [ "$cores" -lt 1 ]; then cores=1; fi
SHARDS="${SHARDS:-$cores}"

# round robin, so that neighbouring heavy requests spread; every shard's file is made first, for a
# REQ of fewer lines than shards
i=0
while [ "$i" -lt "$SHARDS" ]; do : > "$shards/req.$i"; i=$((i + 1)); done
awk -v n="$SHARDS" -v dir="$shards" '{ print > (dir "/req." ((NR - 1) % n)) }' "$REQ"

i=0
pids=""
while [ "$i" -lt "$SHARDS" ]; do
  # shellcheck disable=SC2086 -- ORACLE may be a multi-word command (the interpreter backend)
  $ORACLE < "$shards/req.$i" > "$shards/out.$i" &
  pids="$pids $!"
  i=$((i + 1))
done

# every shard must end well and reply to each of its requests
i=0
failed=0
for pid in $pids; do
  status=0
  wait "$pid" || status=$?
  asked=$(wc -l < "$shards/req.$i")
  replied=$(wc -l < "$shards/out.$i")
  if [ "$status" -ne 0 ] || [ "$replied" -ne "$asked" ]; then
    printf 'selftest: shard %s of %s failed: exit status %s, %s replies to %s requests\n' \
      "$i" "$SHARDS" "$status" "$replied" "$asked" >&2
    failed=1
  fi
  i=$((i + 1))
done
if [ "$failed" -ne 0 ]; then exit 1; fi

# the replies back in the order of the requests
awk -v n="$SHARDS" -v dir="$shards" '{ getline reply < (dir "/out." ((NR - 1) % n)); print reply }' \
  "$REQ" > "$actual"

# `ping`'s "version" is the current git commit and "dirty" whether the tree has uncommitted
# changes, neither of which a fixture committed at one commit can pin against a later one, or a
# working tree that may or may not be clean when the self-test runs; both normalised out of both
# sides before the diff, so the self-test checks everything `ping` reports except those two
# always-moving fields.
norm() {
  sed -E 's/"version":"[0-9a-fA-F]+"/"version":"GITREV"/; s/"dirty":(true|false)/"dirty":DIRTY/' "$1"
}
norm "$EXPECTED" > "$expected_norm"
norm "$actual" > "$actual_norm"

if diff -u "$expected_norm" "$actual_norm"; then
  printf 'selftest: output matches %s (version/dirty fields normalised)\n' "$EXPECTED"
else
  printf 'selftest: output differs from %s\n' "$EXPECTED"
  exit 1
fi

# The unsound oracle (UNSOUND=1) has no soundness to check: the diff is all its self-test is.
if [ -n "${UNSOUND:-}" ]; then exit 0; fi

# Required, not optional: a missing `python3` fails the self-test loudly rather than the
# diff above silently standing in for the soundness check it never ran.
if ! command -v python3 >/dev/null 2>&1; then
  printf 'selftest: python3 not found -- cannot run check_sound.py\n' >&2
  exit 1
fi
python3 experiments/oracle/check_sound.py "$REQ" "$actual"
# the list of `ping` against what the dispatcher serves
# shellcheck disable=SC2086
python3 experiments/oracle/check_ops.py $ORACLE
