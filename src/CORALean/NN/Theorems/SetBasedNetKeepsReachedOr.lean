module

public import CORALean.NN.Definitions.SetBasedNetBounding

@[expose] public section

/-!
# Two sound sets of exclusions together are sound

## Inputs
* `H` – what a remembered side says about an input
* `f` – the network
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `x` – the box's center
* `r` – the box's radius
* `c` – its case
* `σ` – its remembered sides
* `e` – exclusions
* `e'` – further exclusions

## Hypotheses
* `h` – the first are sound
* `h'` – the second are sound

## Conclusion
* a polytope excluded by either is excluded soundly
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.keepsReached_or {H : SetBasedNet.Side → Vec ℝ n → Prop}
    {f : Vec ℝ n → Vec ℝ k} {A : Fin P → Mat 𝕋 K k} {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ}
    {margin : 𝕋} {x r : Vector 𝕋 n} {c : ℕ} {σ : List SetBasedNet.Side} {e e' : List Bool}
    (h : SetBasedNet.KeepsReached H f A b pc margin x r c σ e)
    (h' : SetBasedNet.KeepsReached H f A b pc margin x r c σ e') : -- --- CONCL ---
    SetBasedNet.KeepsReached H f A b pc margin x r c σ
      (List.zipWith (· || ·) e e') := by -- --- PROOF ---
  intro z hz hσ p hpc hbad
  have h1 := h z hz hσ p hpc hbad
  have h2 := h' z hz hσ p hpc hbad
  rw [List.getD_eq_getElem?_getD] at h1 h2 ⊢
  rw [List.getElem?_zipWith]
  cases h3 : e[p.val]? <;> cases h4 : e'[p.val]? <;> simp_all

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
