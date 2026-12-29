module

public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Operations.HoldsRows
public import CORALean.Global.LinProg.Certify.Theorems.ContainedCertifiedSubset

@[expose] public section

/-!
# A box proved to hold a polytope does

The answer `true` of `holdsRows` is the inclusion of the real points.

## Inputs
* `C` – normals of the polytope
* `d` – offsets of the polytope
* `X` – box

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* every point of the polytope lies in the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- The points of the stored rows are those of the matrix. -/
private theorem aux_rowsOf (C : Mat 𝕋 k n) (d : Vec 𝕋 k) (x : Vec ℝ n) : -- --- CONCL ---
    x ∈ (Interval.step_rowsOf C d).toSet n
      ↔ ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i) := by -- --- PROOF ---
  have hrow : ∀ i : Fin k, HalfspaceRows.rowValue
      ((Interval.step_rowsOf C d).A.getD i #[]) x = (toRealMat C *ᵥ x) i := fun i => by
    simp [HalfspaceRows.rowValue, Interval.step_rowsOf, Array.getD, Matrix.mulVec,
      dotProduct, toRealMat]
  have hoff : ∀ i : Fin k, (Interval.step_rowsOf C d).b.getD i zero = d i := fun i => by
    simp [Interval.step_rowsOf, Array.getD]
  constructor
  · intro h i
    have := h.1 i (by simp [Interval.step_rowsOf])
    rwa [hrow, hoff] at this
  · refine fun h => ⟨fun i hi => ?_, fun i hi => by simp [Interval.step_rowsOf] at hi⟩
    have hik : i < k := by simpa [Interval.step_rowsOf] using hi
    have := h ⟨i, hik⟩
    rwa [← hrow, ← hoff] at this


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.holdsRows_sound {C : Mat 𝕋 k n} {d : Vec 𝕋 k} {X : Interval (Vec 𝕋 n)}
    (h : X.holdsRows C d = true) : -- --- CONCL ---
    {x | ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)} ⊆ X.toSet := by -- --- PROOF ---
  intro x hx
  obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
  have hP := (aux_rowsOf C d x).mpr hx
  have key : ∀ (a : 𝕋) (A : Mat 𝕋 n n) (b : Vec 𝕋 n),
      (∀ i l, toReal (A i l) = if l = i then toReal a else 0) →
      LinProg.containedCertified FloatOps.zero (Interval.step_rowsOf A b)
        (Interval.step_rowsOf C d) = true → ∀ j, toReal a * x j ≤ toReal (b j) := by
    intro a A b hA hab j
    have hs := (LinProg.containedCertified_subset (by rw [toReal_zero])
      (by simp [Interval.step_rowsOf]) (by simp [Interval.step_rowsOf])
      (by simp [Interval.step_rowsOf]) (by simp [Interval.step_rowsOf]) hab).2 hP
    -- the row `j` has one entry
    have h := (aux_rowsOf _ b x).mp hs j
    simpa [Matrix.mulVec, dotProduct, toRealMat, hA] using h
  intro j
  have h3 := key FloatOps.one _ _ (fun i l => by
    simp only [diagonalBlock, eq_comm (a := l)]; split_ifs <;> simp [toReal_one, toReal_zero]) h₁ j
  have h4 := key (FloatOps.neg FloatOps.one) _ _ (fun i l => by
    show toReal (FloatOps.neg _) = _
    simp only [diagonalBlock, eq_comm (a := l), toReal_neg]
    split_ifs <;> simp [toReal_one, toReal_zero]) h₂ j
  change toReal (FloatOps.neg FloatOps.one) * x j ≤ toReal (FloatOps.neg (X.inf j)) at h4
  rw [toReal_one, one_mul] at h3
  rw [toReal_neg, toReal_neg, toReal_one] at h4
  exact ⟨show toReal (X.inf j) ≤ x j by linarith, h3⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
