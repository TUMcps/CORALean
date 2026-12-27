#!/bin/sh
# Both self-tests of the oracle against the linked binaries, at the same time; the step of
# `.gitlab-ci.yml`'s `build` job. A self-test that already passed is not repeated: the oracle
# is a function of its requests, so the same binary, requests, expected replies and checking
# scripts give the same result. What passed is remembered by the hash of all of them, as an
# empty file in `$LAKE_CACHE_DIR/selftests` (the job's cache); without LAKE_CACHE_DIR, or with
# FORCE=1, both run. A merge request that does not touch what the oracle imports links the same
# binaries and saves the four to ten minutes that they take.
#
#   sh scripts/build/oracle-selftests.sh      writes selftest.log and selftest-unsound.log

set -eu

cd "$(dirname "$0")/../.."

DIR=experiments/oracle
BIN=.lake/build/bin
stamps="${LAKE_CACHE_DIR:+$LAKE_CACHE_DIR/selftests}"

# the hash of everything that decides a self-test: binary, requests, expected replies, scripts
key() {
  cat "$1" "$2" "$3" "$DIR/selftest.sh" "$DIR/check_sound.py" "$DIR/check_ops.py" | sha256sum | cut -d' ' -f1
}

# once BINARY REQUESTS EXPECTED LOG UNSOUND
once() {
  hash=$(key "$1" "$2" "$3")
  if [ -n "$stamps" ] && [ -z "${FORCE:-}" ] && [ -f "$stamps/$hash" ]; then
    printf 'selftest: %s passed already with these requests (%s)\n' "$1" "$hash" > "$4"
    touch "$stamps/$hash"
    return 0
  fi
  UNSOUND="$5" ORACLE="$1" REQ="$2" EXPECTED="$3" sh "$DIR/selftest.sh" > "$4" 2>&1 || return 1
  if [ -n "$stamps" ]; then
    mkdir -p "$stamps"
    : > "$stamps/$hash"
  fi
}

once "$BIN/oracle" "$DIR/requests.jsonl" "$DIR/expected.jsonl" selftest.log "" &
sound=$!
once "$BIN/oracle-unsound" "$DIR/requests-unsound.jsonl" "$DIR/expected-unsound.jsonl" selftest-unsound.log 1 &
unsound=$!
status=0
wait "$sound" || status=1
wait "$unsound" || status=1
cat selftest.log selftest-unsound.log

# the stamps of the last two months are enough
if [ -n "$stamps" ] && [ -d "$stamps" ]; then find "$stamps" -type f -mtime +60 -delete; fi
exit "$status"
