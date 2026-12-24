# Contributing

Most of this code was written by AI agents (Claude) under human direction and review. Lean's kernel checks every proof, so
review goes into what the kernel cannot judge: whether the statements and definitions match the papers and CORA.

`scripts/check-conventions.sh` and the scripts in `scripts/conventions/` check most rules below; each message says what to do.
This page says what the rules are for, and what no script can see.

## Source layout

| Folder of `src/CORALean/` | Holds |
| --- | --- |
| `Global/` | array types, the scalar, linear programming, support functions, the cost model; `Float/`: the floating-point scalars |
| `ContSet/<Rep>/` | one set representation each, split into `Real/` and `Float/`; `Conversion/`: one file per ordered pair |
| `Specification/` | safe and unsafe sets, STL |
| `ContDynamics/<Class>/`, `DiscrDynamics/`, `HybridDynamics/` | the system classes and their reachability |
| `NN/` | neural networks, layer by layer |
| `Examples/` | proved use sites; `Demo.lean` and `Bench/` run |

Only representations are split into `Real/` and `Float/`, because only there the data differs. Everywhere else an algorithm is written
once over the scalar `𝕋`; facts that only ℝ has are in `Theorems/Real/`.

### File roles

| File | Holds |
| --- | --- |
| `<Name>.lean` | the type and what it denotes |
| `Definitions/` | meanings: propositions, sets, exact objects; may be `noncomputable` |
| `Operations/` | algorithms, one per file, as CORA has one per file |
| `Theorems/` | guarantees, one per file, named after the theorem |
| `Counterexamples/` | refutations of a printed statement or of CORA's code |
| `Complexity/Space/`, `Complexity/Time/` | proved sizes, asserted costs |
| `Interfaces.lean`, `Instances.lean` | the classes; their instances |
| `API.lean` | imports only: the entry point from outside. Inside the project import the exact module |

- `Real/` never imports `Float/`. A theorem file defines nothing, and an operation file states no theorem.
- An operation implemented by conversion imports the conversion's file, never an `API.lean`.
- An omission from an `API.lean` is stated in its docstring: `` `Float/` is deliberately not collected here ``.

### Main-type files

The file of a type holds the type, its denotation (`toSet`; for a system `IsTrajectory` with CORA's output) and nothing else.
Theorems, `materialise` and predicates such as `IsValid` have their own files. It cites the publication that introduces the
type, or says `None: <reason>`.

### Counterexamples

- A **model** is CORA's code as printed, named `…Cora`; its **refutation** is in the same file. A repaired statement is library
  content and goes to `Theorems/`.
- **A bug in CORA** is recorded in two places: the `cora-issue — …` note of its row in `references/coverage/`, with the case, the fix and
  the witness, and an entry of `experiments/paper/cora-bugs.json`. An error in a paper goes under `## Findings` of its page.

### Small declarations

A declaration of at most five code lines (its docstring counts) is a section of its directory's `Basic.lean`: a banner with its
name, its own author block, then the declaration. Sections that share `namespace`, `open` and `variable` lines form one block; the
order is alphabetical unless one uses another. A declaration keeps its own file if moving it would close an import cycle, or if it is a
main type, a counterexample, has a `## References` block, or is linked by the paper's bug table. `scripts/conventions/check-basic-bundles.py` decides.

### `aux_` and `step_`

- `aux_`: a private helper of one file, under the banner `AUXILIARY`. An instance is never `aux_`.
- `step_`: a public step of the algorithm of its file, under `STEPS`, with `@[step_of X]`. Only the file and its satellites (theorem files that
  carry the algorithm's name) may use it; Lean checks that (`Global/StepOf.lean`).
- A public theorem with exactly one user is an `aux_` lemma of that user, unless a page, an example or a review stamp refers to it.

#### A step of one algorithm is `step_` or `aux_`

An operation that only one other algorithm reads stands in that algorithm's file. It keeps its own file if the paper prints it as an
algorithm of its own, two algorithms read it, or it has theorems of its own.

### Section markers

`BEGIN CODE`, `STEPS`, `AUXILIARY`, `MAIN THEOREM` (or `DEFINITION`, `TYPE`, `INSTANCE`) directly above the main declaration, `END OF CODE`. A
statement or proof of five lines or more carries `-- --- CONCL ---` after the binders and `-- --- PROOF ---` after `:= by`.

### A size is proved; a running cost is asserted

How large a result is follows from the definition, so it is a theorem. What running it costs does not: `…Cost` is a `def` against the
model in `Global/Cost.lean`, justified in its docstring. Never present it as a theorem about the definition. Proved are only its
monotonicity, its composition along an algorithm and the `O` form. Use the lemmas of the cost primitives, do not unfold them.

## Design

- **One class per operation** (`Plus`, `Reduce`, ...). An algorithm asks for the operations it calls; there is no bundle of all of them.
- **Generic over the ambient type:** `Zonotope (Mat ℝ n m)` is CORA's `matZonotope`. A float type is as generic as its real twin.
- **A representation that stores another one uses its operations** (`ConZonotope` has an `HPolytope`). A missing operation is added
  there; an exception says so in its docstring, `Not the constraint's work (<kind>): <reason>`.
- **Two bounds of one quantity are an `Interval`.** Two different quantities are a small structure with named fields, not `.1` and `.2`.
- **A discrete-time class has the fields of its continuous twin.**
- **`Vec ℝ n` carries the sup norm;** `‖·‖₂` is separate (`Global/EuclideanNorm.lean`).

### Naming

Names follow CORA (`plus`, `mtimes`, `reduce`, `center`), variables follow the paper.

| Name | Meaning |
| --- | --- |
| `_outer`, `_inner`, `_exact` | the result contains the true set, lies in it, equals it for every input |
| `_refines` | the same against the real counterpart |
| `Source.target_contains` | containment between two representations |
| `LinearSys.reach`, `reachFloat`, `reachExact` | the paper's algorithm, its rounded form, the true set |
| `X.Encloses f` | `X` encloses the exact object `f`; not `Sound`, which names a correctness bundle |
| `Is…`, `Has…`, or a verb such as `Holds` | a proposition, so that `X.Name args` reads as a statement |

A set defined by trajectories ends in `Exact`. No `temp`. Write `-A`, not a lambda over `neg`. The main theorem of an operation that
returns `Option` says `∀ E ∈ f …, claim`.

### Notation

`s₁ ⊞ s₂` is `plus`; it is not `+`, since it is only outer. Families have a notation (`𝒵`, `ℐ`, and `𝒵[𝕋]` in the float layer), defined
in the `Instances.lean` of the representation; use it, not `fun k => Zonotope (Vec 𝕋 k)`. At an interval matrix write `mtimes (𝕄 := ℐ) …`. A
word used as a token of a notation is no longer free as a name: do not take English words.

## The two layers

`Real` is the specification, `Float` refines it, so its guarantees follow by transitivity.

- **New work has both layers.** A file with only the real half says why in its module docstring. In `Specification/` the sentence starts with
  `Real-only, a specification:` or `Refinement pending:`.
- **The float layer runs:** nothing in it is `noncomputable`. Tuning parameters are computed too (a bisection, a checked search), never chosen by
  `Nat.find` or `Classical.choose`. In the real layer `noncomputable` needs ℝ or a reason.
- **A float definition that computes before it is indexed returns data.** A `def` of type `Vec` or `Mat` is compiled with the index as an
  argument, so whatever stands before the `fun` runs again at every access: return the `Interval` or `Vector` that holds the result.
- **A float definition computes something the exact one does not.** `X.nominal.op args` under a second name is refused.

### The error box and `absorbRounding`

A float set denotes `nominal ⊕ I_error`: rounding is always recorded, never folded in silently. `absorbRounding` moves the box into the
parameters, with the theorem `absorbRounding_outer`; it may round itself, so the box need not be zero afterwards. Equality rows record their
rounding in a field `<name>_error`. A type without a box says ``There is no `I_error` and no `absorbRounding`: <reason>``.

### The scalars

| Scalar | Trust |
| --- | --- |
| `Dyadic`, `IEEE`, `FixedPoint` | every obligation is a theorem |
| `Hardware` (binary64) | the axiom `trustedHardware`, false outside the normal range: no guarantee on its own (README, "The trust base") |
| `Flint`, optional | the axiom `trustedFlint` |
| `Nearest`, for benchmarks and CORA++ | the axiom `nearestUnsound`, false by design; no result may rest on it |

There are no other axioms; `scripts/check-axioms.sh` checks this on the built tree. An oracle operation whose theorem needs a hand-built
model calls `DtypeOps.requireUnguaranteed`.

## Certificates, not algorithms

A solver stays outside the trusted base: it proposes, and the proof checks. A `SupportBound S c` is a number with the proof that no point
of `S` exceeds it in direction `c`; weak duality makes one from any dual solution. Write such an operation as `ofBounds` over the directions
the caller names; the choice of directions affects precision only. `FloatBound` is the same with a float value.

**Ask an oracle only about bounded sets.** Over a class with an unbounded member it does not exist, and every theorem that takes it is empty.

## Verification

- `Specification` turns an outer approximation into an answer; the converse fails, so a failed check is no counterexample.
- `reach` returns an `Option`: `none` where a run cannot certify its own conditions. State guarantees at `… = some R` or `∈`, never with a `match`
  whose `none` arm is `True`.

## Proofs

- Explicit proofs, no search tactics, no `sorry`. `maxHeartbeats` is 40000; a higher limit needs a reason in one line, above the docstring.
- Import Mathlib in the file that uses it, never through a shared file.
- **`aux_sum_univ_<op>`:** an operation that changes a size has its own copy of `Fin.sum_univ_add`; the general one does not unify.
- **If `exact lemma` hangs,** bind the lemma first (`have h := …`, then rewrite the goal, then `exact h`), and say in a comment that the order matters.

### Name what repeats

A term that a statement or a proof uses more than once gets a name: `let` in a statement, `set` or `have` in a proof, with the paper's symbols.

## Documentation

- The module docstring says what the file is for and what is not obvious: departures from CORA or the paper, the hypothesis that does the
  work. It describes the current state, not its history.
- **Limits:** module docstring 12 lines (`API.lean` 25), a declaration's docstring 3, an inline comment 1, at least one comment per 20 lines.
- A definition lists `## Inputs` and `## Output`, a theorem `## Inputs`, `## Hypotheses` and `## Conclusion`, with the names of the binders in order.
  Every other declaration has its own docstring in words.
- **A sentence about something missing goes stale.** Whoever fills the gap removes it (`scripts/tools/stale-claims.py` finds some). Look at the tree
  before you believe that something is impossible.

### Algorithms read like the paper

A definition that cites a paper's algorithm has one named `let` per printed step, in the paper's symbols, under a comment `-- <n>. …`
(model: `Taylm.rangeBound`). Side conditions belong to the theorem.

### References

- Cite the result, `[1, Prop. 3.1]`, and define the number under `## References`. Cite the paper that states it, after reading it in the publisher's
  or arXiv's PDF (ar5iv renumbers results), and only for what it says. No theses; a book where no paper exists.
- Every cited publication has a page `references/<year>/…` with one BibTeX entry. What cannot be confirmed stays blank.
  `scripts/paper/render-references.py` writes the lines in the docstrings from it.
- **A row claims what its theorem proves.** An enclosure is no equality, a sufficient condition no equivalence, a sup-norm bound no
  `‖·‖₂` bound. The second column states the paper, never the Lean; remarks stand in the third. A true `—` is better than a wrong link.
- After a change of a row run `scripts/check-references.py --fix` and `scripts/formalization-stats.py`. See [references/README.md](references/README.md).

## Writing

For every `.md` file, checked by `scripts/conventions/check-readability.py`: one thing per paragraph (at most 15 lines, a list item 8), table cells up
to 900 characters, sentences up to 60 words. Restructure instead of appending, and remove what a new rule replaces.

## The module header

`module`, blank line, the `public import`s, blank line, `@[expose] public section`, blank line, the module docstring, the author block. A
change of a proof then rebuilds only its own file. Files under `Examples/` are no modules.

## Import guards and layering

- A few files are imported by most of the tree. Their `-- Import guards` state what must stay out of their closure (`assert_not_exists`,
  `assert_not_imported`). To change one, edit the file and its count in `GUARDED_FILES` together and give the reason in the commit.
- `Global/` imports no other layer, `ContSet/` no dynamics, networks or specifications, and only `Examples/` imports `HybridDynamics/`.

## Author blocks

```lean
-- Authors:       Claude Sonnet 5.5
-- Written:       16-August-2026
-- Last update:   ---
-- Reviewed:      ---
```

- `Authors:` names the models that wrote the file; `Reviewed:` only persons, `DD-Month-YYYY (Name)`.
- A change keeps the stamp and its date, unless a statement or definition now says something different or the proof idea is new. `Last update:`
  moves only for such real content, not for renames, moves or comments.
- `python3 scripts/review.py` picks a file or section to review.

## Tooling

```bash
git config core.hooksPath .githooks            # once per clone: the checks before a commit
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true    # a fresh worktree builds in seconds
lake exe cache get && lake build
scripts/check-conventions.sh                   # text only; --staged for the changed files
python3 scripts/check-references.py            # the pages against the tree
scripts/check-demo.sh                          # what the demo prints, so that a wider enclosure is noticed
scripts/check-axioms.sh                        # needs a build
```

- `.mcp.json` registers the lean-lsp server (needs `uv`); build once before using it.
- **An example proves that the library fits together; the demo shows that its bounds stay tight.** A new target goes into `lakefile.toml` and
  `check-conventions.sh`.
- A new rule comes with its check and without a list of exceptions.

## Landing work

- Nothing is pushed to `main`; everything lands by a merge request, squashed, when its pipeline is green. Its title becomes the commit's subject, and
  `Closes #N` closes the issue even in "closes #N in part".
- `python3 scripts/gl.py mr new <branch> "<title>" desc.md` opens one, `mr merge <n>` merges it; the token is read from
  `$CORALEAN_GITLAB_TOKEN` or `~/.ssh/coralean_gl.token`.
- A branch stacked on a squashed one: check that `main` has the tree of the merged ancestor, then `git merge -s ours origin/main`.
- `main` is mirrored to the public [GitHub repository](https://github.com/TUMcps/CORALean), and each merge publishes the oracle that CORA++ pins: no
  private data, no large files.
- Open work is one [issue](https://gitlab.lrz.de/cps/CORALean/-/issues) per task; there is no roadmap file.
