module

public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.HybridDynamics.Operations.LinearResetSynchronizeCora

@[expose] public section

/-!
# The synchronized reset is the sum of the resets

At the reals the reset `LinearReset.synchronizeCora` returns maps a state and an input to the sum
of the images under the resets, plus the value of the state at every coordinate of `idStates`.

## Inputs
* `A` – state matrices of the resets
* `B` – input matrices
* `c` – offsets
* `idStates` – states that no reset maps
* `x` – state
* `u` – input vector of the resets
* `a` – a row

## Hypotheses
* none

## Conclusion
* row `a` of the synchronized reset is the sum of the rows `a` of the resets and of the identity
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {k n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A fold of additions is the initial value plus the sum. -/
private theorem LinearReset.aux_foldl_add {ι : Type} (f : ι → ℝ) (l : List ι)
    (z : ℝ) : -- --- CONCL ---
     l.foldl (fun acc j => addUp acc (f j)) z = z + (l.map f).sum := by -- --- PROOF ---
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    exact add_assoc _ _ _

/-- The matrices added one after the other are their sum. -/
private theorem LinearReset.aux_sum {r s : ℕ} (M : Fin k → Fin r → Fin s → ℝ) (a : Fin r)
    (b : Fin s) : -- --- CONCL ---
    LinearReset.step_sumCora M a b = ∑ j, M j a b := by -- --- PROOF ---
  have gen : ∀ (l : List (Fin k)) (z : Fin r → Fin s → ℝ),
      (l.foldl (fun acc j => fun a b => addUp (acc a b) (M j a b)) z) a b
        = l.foldl (fun acc j => addUp acc (M j a b)) (z a b) := by
    intro l
    induction l with
    | nil => intro z; rfl
    | cons j l ih => intro z; exact ih _
  refine (gen _ _).trans ?_
  rw [LinearReset.aux_foldl_add, Fin.sum_univ_def]
  exact zero_add _


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearReset.synchronizeCora_apply (A : Fin k → Mat ℝ n n) (B : Fin k → Mat ℝ n m)
    (c : Fin k → Option (Vec ℝ n)) (idStates : Finset (Fin n)) (x : Fin n → ℝ) (u : Fin m → ℝ)
    (a : Fin n) : -- --- CONCL ---
    let out := LinearReset.synchronizeCora A B c idStates
    ∑ s, out.1 a s * x s + ∑ b, out.2.1 a b * u b + out.2.2 a
      = ∑ j, (∑ s, A j a s * x s + ∑ b, B j a b * u b + (c j).elim 0 (fun w => w a))
        + if a ∈ idStates then x a else 0 := by -- --- PROOF ---
  intro out
  -- the offsets added where there are any
  have hc : out.2.2 a = ∑ j, (c j).elim 0 (fun w => w a) := by
    have gen : ∀ (F : Vec ℝ n → Fin k → Vec ℝ n),
        (∀ z j, F z j a = z a + (c j).elim 0 (fun w => w a)) → ∀ (l : List (Fin k)) (z : Vec ℝ n),
          (l.foldl F z) a = z a + (l.map fun j => (c j).elim 0 (fun w => w a)).sum := by
      intro F hF l
      induction l with
      | nil => simp
      | cons j l ih =>
        intro z
        rw [List.foldl_cons, ih, hF, List.map_cons, List.sum_cons, add_assoc]
    simp only [out, LinearReset.synchronizeCora]
    refine (gen _ (fun z j => ?_) _ _).trans ?_
    · cases c j with
      | none => exact (add_zero _).symm
      | some w => rfl
    rw [Fin.sum_univ_def]
    exact zero_add _
  -- the identity adds the state itself
  have hA : ∀ s, out.1 a s = (∑ j, A j a s) + if a = s ∧ a ∈ idStates then 1 else 0 := by
    intro s
    simp only [out, LinearReset.synchronizeCora]
    split
    · rename_i h
      simp [LinearReset.aux_sum, h]
    · simp only [LinearReset.aux_sum, Fin.val_inj]
      rfl
  have hB : ∀ b, out.2.1 a b = ∑ j, B j a b := fun b => LinearReset.aux_sum B a b
  have hid : ∑ s, (if a = s ∧ a ∈ idStates then (1 : ℝ) else 0) * x s
      = if a ∈ idStates then x a else 0 := by
    by_cases h : a ∈ idStates <;> simp [h, ite_mul]
  simp only [hA, hB, hc, add_mul, Finset.sum_add_distrib, hid, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun s j => A j a s * x s),
    Finset.sum_comm (f := fun b j => B j a b * u b)]
  ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
