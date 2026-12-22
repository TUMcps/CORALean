module

public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinPass
public import CORALean.ContSet.Interval.Float.Theorems.ContractHalfspaceOuter
public import CORALean.ContSet.Interval.Float.Theorems.ContractHalfspaceRowSumOuter
public import CORALean.ContSet.Interval.Float.Theorems.IntersectionExact
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# A pass of Fourier-Motzkin encloses, with any sound cut and in any order

[1, Prop. 3] for the stored floats: where a cut keeps every point of its box in its halfspace, a
pass over any rows in any order keeps every point of the box that meets `C x ≤ d`.
`Interval.contractHalfspace_outer` and `Interval.contractHalfspaceRowSum_outer` are the two cuts of
CORA.cpp's `fourier_motzkin_order`.

## Inputs
* `cut` – the contraction of a box by a halfspace
* `rows` – the rows, in the order of the eliminations
* `C` – constraint matrix
* `d` – constraint offset
* `B` – initial bounds
* `x` – point

## Hypotheses
* `hcut` – `cut` keeps every point of its box in its halfspace
* `hx` – `x` lies in `B`
* `hC` – `x` satisfies every row `C x ≤ d`

## Conclusion
* `x` lies in the bounds after the pass

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {p q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.fourierMotzkinPass_outer {cut : ConZonotope.HalfspaceCut 𝕋 q}
    (hcut : cut.KeepsHalfspace) (rows : List (Fin p)) (C : Mat 𝕋 p q) (d : Vec 𝕋 p)
    (B : Interval (Vec 𝕋 q)) {x : Vec ℝ q} (hx : x ∈ B.toSet)
    (hC : ∀ i, ∑ j, toReal (C i j) * x j ≤ toReal (d i)) : -- --- CONCL ---
    x ∈ (ConZonotope.fourierMotzkinPass cut rows C d B).toSet := by -- --- PROOF ---
  -- the fold keeps `x` in the running box, each row's cut of `B` containing it
  have key : ∀ (l : List (Fin p)) (J : Interval (Vec 𝕋 q)), x ∈ J.toSet →
      x ∈ (l.foldl (fun J i => (J.intersection (cut B (C i) (d i))).materialise) J).toSet := by
    intro l
    induction l with
    | nil => exact fun J hJ => hJ
    | cons i l ih =>
      intro J hJ
      refine ih _ ?_
      beta_reduce
      rw [Interval.materialise_eq, Interval.intersection_exact]
      exact ⟨hJ, hcut B (C i) (d i) x hx (hC i)⟩
  exact key _ B.materialise (by rw [Interval.materialise_eq]; exact hx)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
