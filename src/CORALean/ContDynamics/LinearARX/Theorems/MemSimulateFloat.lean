module

public import CORALean.ContDynamics.LinearARX.Operations.SimulateFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesMem
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# A run of the ARX model lies in the boxes of `simulateFloat`

The windows of the real run, by induction on their start: the row of the lags times the window is
the sum over the lags (`aux_lagRow_mulVec`). An outer statement.

## Inputs
* `sys` – ARX system
* `y₀` – first `p` outputs
* `u` – input signal
* `y` – outputs of the run
* `k` – time point

## Hypotheses
* `h₀` – run starts with `y₀`
* `hy` – run follows the model

## Conclusion
* output lies in its box
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [SoundFloatArithmetic 𝕋] [FloatOps 𝕋] in
/-- The row of the lags times a window, lag by lag. -/
private theorem LinearARX.aux_lagRow_mulVec (M : Fin p → Mat ℝ q m) (z : Vec ℝ
    (p * m)) : -- --- CONCL ---
    LinearARX.step_lagRow M *ᵥ z
      = ∑ a, M a *ᵥ fun b => z (finProdFinEquiv (Fin.rev a, b)) := by -- --- PROOF ---
  funext i
  rw [Finset.sum_apply]
  show ∑ s : Fin (p * m), LinearARX.step_lagRow M i s * z s = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← Equiv.sum_comp Fin.revPerm fun a => _]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [LinearARX.step_lagRow, mulVec, dotProduct]

/-- The next output of the model lies in the box of the next output. -/
private theorem LinearARX.aux_next_mem (sys : LinearARX 𝕋 q m p) (u : ℕ → Vec 𝕋 m) (k : ℕ)
    {W : Interval (Vec 𝕋 (p * q))} {y : ℕ → Vec ℝ q} (hW : LinearARX.stack p y k ∈ W.toSet)
    (hy : y (k + p) = ∑ i : Fin p, toRealMat (sys.Abar i) *ᵥ y (k + p - (i + 1))
      + ∑ j : Fin (p + 1), toRealMat (sys.Bbar j) *ᵥ toRealVec (u (k + p - j))) : -- --- CONCL ---
    y (k + p) ∈ (sys.step_nextFloat u k W).toSet := by -- --- PROOF ---
  rw [LinearARX.step_nextFloat, Interval.materialise_eq]
  refine Interval.plus_outer _ _ ⟨_, Interval.mtimes_mem _ _ rfl W hW, _,
    Interval.mtimes_mem _ _ rfl _ (Interval.mem_point _), ?_⟩
  rw [hy]
  -- both rows, lag by lag
  have h1 := LinearARX.aux_lagRow_mulVec (fun a => toRealMat (sys.Abar a)) (LinearARX.stack p y k)
  have h2 := LinearARX.aux_lagRow_mulVec (fun a => toRealMat (sys.Bbar a))
    (toRealVec (LinearARX.step_window (p + 1) u k))
  refine (congrArg₂ (· + ·) h1 h2).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun a _ => congrArg _ (funext fun b => ?_)
    have := a.isLt
    simp only [LinearARX.stack, Equiv.symm_apply_apply, Fin.val_rev]
    congr 1; omega
  · refine Finset.sum_congr rfl fun a _ => congrArg _ (funext fun b => ?_)
    have := a.isLt
    simp only [LinearARX.step_window, toRealVec, Equiv.symm_apply_apply, Fin.val_rev]
    congr 2; omega


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearARX.mem_simulateFloat (sys : LinearARX 𝕋 q m p) (y₀ : Vec 𝕋 (p * q))
    (u : ℕ → Vec 𝕋 m) {y : ℕ → Vec ℝ q}
    (h₀ : ∀ (k : Fin p) b, y k b = toReal (y₀ (finProdFinEquiv (k, b))))
    (hy : ∀ k, p ≤ k → y k = ∑ i : Fin p, toRealMat (sys.Abar i) *ᵥ y (k - (i + 1))
      + ∑ j : Fin (p + 1), toRealMat (sys.Bbar j) *ᵥ toRealVec (u (k - j)))
      (k : ℕ) : -- --- CONCL ---
    y k ∈ (sys.simulateFloat y₀ u k).toSet := by -- --- PROOF ---
  -- the windows, by induction on their start
  have hW : ∀ k, LinearARX.stack p y k ∈ (sys.step_windowFloat y₀ u k).toSet := by
    intro k
    induction k with
    | zero =>
      have e : LinearARX.stack p y 0 = toRealVec y₀ := by
        funext s
        simp only [LinearARX.stack, Nat.zero_add]
        rw [h₀, Prod.mk.eta, Equiv.apply_symm_apply]; rfl
      rw [e]; exact Interval.mem_point y₀
    | succ k ih =>
      have hn := LinearARX.aux_next_mem sys u k ih (hy (k + p) (Nat.le_add_left _ _))
      rw [LinearARX.step_windowFloat, Interval.materialise_eq]
      intro s
      show toReal (dite _ _ _) ≤ LinearARX.stack p y (k + 1) s
        ∧ LinearARX.stack p y (k + 1) s ≤ toReal (dite _ _ _)
      have hs := (finProdFinEquiv.symm s).1.isLt
      -- a block that moves up, or the new output
      split_ifs with h
      · have := ih (finProdFinEquiv (⟨_, h⟩, (finProdFinEquiv.symm s).2))
        have e : LinearARX.stack p y k (finProdFinEquiv (⟨_, h⟩, (finProdFinEquiv.symm s).2))
            = LinearARX.stack p y (k + 1) s := by
          simp only [LinearARX.stack, Equiv.symm_apply_apply]; congr 1; omega
        rw [← e]; exact this
      · have := hn (finProdFinEquiv.symm s).2
        have e : y (k + p) (finProdFinEquiv.symm s).2 = LinearARX.stack p y (k + 1) s := by
          simp only [LinearARX.stack]; congr 1; omega
        rw [← e]; exact this
  -- a given output, or the one after its window
  unfold LinearARX.simulateFloat
  split_ifs with h
  · have e : y k = toRealVec fun b => y₀ (finProdFinEquiv (⟨k, h⟩, b)) := funext (h₀ ⟨k, h⟩)
    rw [e]; exact Interval.mem_point _
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + p := ⟨k - p, by omega⟩
    rw [Nat.add_sub_cancel]
    exact LinearARX.aux_next_mem sys u t (hW t) (hy _ (Nat.le_add_left _ _))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
