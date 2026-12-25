#!/usr/bin/env python3
"""The operations `ping` lists are the ones the dispatcher serves.

Every string literal of the oracle's sources is asked as `<class>.<literal>`, for every class of
`handleClassOp`, `interval` and `zonotope`: a name that is not refused as `unknown op` is served.
Fails if a served name is missing from `ping`'s list, or a listed one is not served. Bare names
(`sin` for `interval.sin`) work unlisted and are not asked.

Usage: check_ops.py <oracle command>...; uses only the standard library.
"""

# Authors:       Claude Sonnet 5.6
# Written:       25-December-2026
# Last update:   ---
# Last revision: ---


# ----------------------------------------  BEGIN CODE  ---------------------------------------- #

import json
import pathlib
import re
import subprocess
import sys

SOURCES = pathlib.Path(__file__).parents[2] / "src" / "CORALean" / "Examples" / "Oracle"


# -----------------------------------------  AUXILIARY  ----------------------------------------- #

def candidates() -> list[str]:
    """Every `<class>.<literal>` the dispatcher could serve."""
    sources = {p: p.read_text(encoding="utf-8") for p in sorted(SOURCES.rglob("*.lean"))}
    names = {n for text in sources.values() for n in re.findall(r'"([A-Za-z]\w*)"', text)}
    route = sources[SOURCES / "Ops" / "ClassOps.lean"].split("def handleClassOp", 1)[1]
    classes = {"interval", "zonotope"}
    for arm in re.findall(r'^  \| ((?:"\w+"\s*\|?\s*)+)=>', route, re.MULTILINE):
        classes.update(re.findall(r'"(\w+)"', arm))
    return [f"{c}.{n}" for c in sorted(classes) for n in sorted(names)]


# -------------------------------------------  MAIN  -------------------------------------------- #

def main() -> int:
    with subprocess.Popen(sys.argv[1:], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as oracle:
        def ask(op: str) -> dict:
            oracle.stdin.write(json.dumps({"id": 0, "op": op, "dtype": "binary64"}) + "\n")
            oracle.stdin.flush()
            return json.loads(oracle.stdout.readline())

        listed = {op for op in ask("ping")["ops"] if "." in op}
        served = {op for op in candidates()
                  if not str(ask(op).get("error", "")).startswith("unknown op")}
        oracle.stdin.close()
    for op in sorted(served - listed):
        print(f"check_ops: `{op}` is served but not listed by ping")
    for op in sorted(listed - served):
        print(f"check_ops: `{op}` is listed by ping but not served")
    print(f"check_ops: {len(served)} served, {len(listed)} listed")
    return int(served != listed or not listed)


if __name__ == "__main__":
    raise SystemExit(main())


# --------------------------------------------  END OF CODE  ------------------------------------ #
