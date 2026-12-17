module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearReset.resolveCora`

CORA.cpp's `LinearReset::resolve` in its order, so that a run at the round-to-nearest scalar is
CORA.cpp's bit for bit on its lean backend. The input slots of the components are taken one after
the other, slot `s` being column `s` of `B`. A slot bound to output `l` of component `c` adds the
outer product of its column with row `l` of `C c` (the output matrix of the component on the joint
state) to `A`; a slot bound to global input `a` adds its column times the unit row `e_a` to `Bg`,
which starts at `0`. Each product and each sum is rounded
once. The offset is not changed. `LinearReset.resolve` is the real form, with the feedthrough `D`
and the output offset `q` of CORA; CORA.cpp's outputs are `C x` on the joint state.

## Inputs
* `A` – reset matrix on the joint state
* `B` – input matrix, one column per slot
* `C` – output matrices of the components on the joint state
* `g` – the number of global inputs
* `binds` – the source of every slot: `(none, a)` global input `a`, `(some c, l)` output `l` of `c`

## Output
* the resolved matrix and the matrix of the global inputs, or the error of a bind out of range
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q N S : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One slot added: through the output it is bound to into `A`, or into its global input. -/
@[step_of LinearReset.resolveCora]
def LinearReset.step_addSlotCora {g : ℕ} (B : Mat 𝕋 q S) (C : List (Σ p, Mat 𝕋 p N))
    (acc : Mat 𝕋 q N × Mat 𝕋 q g) (slot : Fin S × (Option ℕ × ℕ)) :
    Except String (Mat 𝕋 q N × Mat 𝕋 q g) :=
  let column : Fin q → 𝕋 := fun r => B r slot.1
  match slot.2 with
  | (none, a) =>
    if a < g then pure (acc.1, fun r b =>
      addUp (acc.2 r b) (mulUp (column r) (if b.val = a then one else zero)))
    else throw s!"resolve: global input {a} of {g}"
  | (some c, l) => match C[c]? with
    | some ⟨p, Cc⟩ =>
      if h : l < p then
        pure (fun r s => addUp (acc.1 r s) (mulUp (column r) (Cc ⟨l, h⟩ s)), acc.2)
      else throw s!"resolve: output {l} of component {c} has {p} rows"
    | none => throw s!"resolve: no output matrix of component {c}"


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearReset.resolveCora (A : Mat 𝕋 q N) (B : Mat 𝕋 q S) (C : List (Σ p, Mat 𝕋 p N))
    (g : ℕ) (binds : Fin S → Option ℕ × ℕ) : Except String (Mat 𝕋 q N × Mat 𝕋 q g) :=
  -- 1. the matrix of the global inputs from zero
  let start : Mat 𝕋 q N × Mat 𝕋 q g := (A, fun _ _ => zero)
  -- 2. every slot into `A` or into its global input
  ((List.finRange S).map fun s => (s, binds s)).foldlM (LinearReset.step_addSlotCora B C) start

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
