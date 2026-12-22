module

public import CORALean.HybridDynamics.Definitions.HybridSystem
public import CORALean.HybridDynamics.Definitions.SoundQueue
public import CORALean.ContSet.ContSet.Interfaces
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `HybridSystem.EnclosesStays`

What the reach queue asks of the visit of one location: for every stay from a state of the entry's
set at a time of its interval that ends by `tFinal`, the end state is in a window whose times hold
the end time, and so is every jump from there in one of the entries. With `dw`, only a jump after a
positive time counts.

## Inputs
* `H` – hybrid system
* `dw` – whether the stays before a jump are positive
* `tFinal` – final time
* `visit` – rule that visits an entry

## Output
* the statement that every visit covers its stays and jumps
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike

variable {L S 𝕋 : Type} {n : ℕ} [ContSetLike S (Vec ℝ n)] [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every answer of `visit` covers the stays from its entry up to `tFinal`, and their jumps. -/
def HybridSystem.EnclosesStays (H : HybridSystem L n) (dw : Bool) (tFinal : 𝕋)
    (visit : HybridVisit L S 𝕋) : Prop :=
  ∀ (idx : ℕ) (p : HybridEntry L S 𝕋), ∀ r ∈ visit idx p,
    ∀ s ∈ Set.Icc (toReal p.tlo) (toReal p.thi), ∀ (τ : ℝ) (x : ℝ → Vec ℝ n),
      H.IsStay p.loc τ x → 0 ≤ τ → x 0 ∈ toSet p.set → s + τ ≤ toReal tFinal →
      (∃ w ∈ r.1, x τ ∈ toSet w.set ∧ s + τ ∈ Set.Icc (toReal w.tlo) (toReal w.thi)) ∧
      ∀ (ℓ' : L) (y : Vec ℝ n), (dw = true → 0 < τ) → H.IsJump p.loc (x τ) ℓ' y →
        ∃ c ∈ r.2, c.loc = ℓ' ∧ y ∈ toSet c.set ∧ s + τ ∈ Set.Icc (toReal c.tlo) (toReal c.thi)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
