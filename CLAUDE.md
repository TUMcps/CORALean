# Working on CORALean

The rules are in [CONTRIBUTING.md](CONTRIBUTING.md); most are checked by `scripts/check-conventions.sh`. Easiest to miss:

- A row in `references/` claims exactly what its theorem proves; an enclosure is no equality.
- Algorithms read like the paper: its symbols, one `let` per step.
- New work has a real and a float layer, and the float layer runs.
- No `sorry`, no new axiom, no search tactics; Mathlib is imported where it is used.
- `Authors:` names your own model; keep `Reviewed:` stamps unless a statement changes.
- Look at the tree before you believe a text that calls something missing or impossible.
- Nothing private: `main` is mirrored to a public repository.

Before a push: `lake build`, `scripts/check-conventions.sh`, `python3 scripts/check-references.py`.
