module

public import CORALean.NN.Operations.IntervalChainSensitivityStack
public import CORALean.NN.Operations.IntervalChainSensitivityStackFloat
public import CORALean.NN.Theorems.ScalarEnclosesVecMem
public import CORALean.NN.Definitions.IntervalChainFloatEncloses
public import CORALean.ContSet.Interval.Float.Theorems.MtimesMem
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.DiagonalMem
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# The float Jacobians enclose the real ones, without smoothness

The chain rule with the stored derivatives: no activation has to be differentiable, so a ReLU
network has no hypothesis left beyond its chain (`IntervalChain.ofReluLayers_encloses`).

## Inputs
* `n` – input width
* `k` – output width
* `c` – float interval chain
* `r` – real interval chain

## Hypotheses
* `hc` – the float chain stands for the real chain

## Conclusion
* at every point of a box, each real Jacobian lies in the float box of its activation
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.sensitivityStack_outer {n k : ℕ} {c : IntervalChain 𝕋 n k}
    {r : Real.IntervalChain n k} (hc : c.Encloses r) : -- --- CONCL ---
    ∀ (X : Interval (Vec 𝕋 n)) (x : Vec ℝ n), x ∈ X.toSet →
      (r.sensitivityStack x).1 ∈ (c.sensitivityStack X).1.toSet ∧
      List.Forall₂ (fun s t => ∃ M : Mat ℝ k s.1, t = ⟨s.1, M⟩ ∧ M ∈ s.2.toSet)
        (c.sensitivityStack X).2 (r.sensitivityStack x).2 := by -- --- PROOF ---
  induction hc with
  | @nil n₀ =>
    -- the identity is the point matrix of the stored diagonal of ones
    intro X x _
    refine ⟨?_, .nil⟩
    set I₁ : Mat 𝕋 n₀ n₀ := diagonalBlock fun _ => one with hI₁
    have h := Interval.mem_point I₁
    have e : (RealImage.realImage I₁ : Mat ℝ n₀ n₀) = 1 := by
      ext i j
      show toReal (I₁ i j) = (1 : Mat ℝ n₀ n₀) i j
      rw [hI₁, toReal_diagonalBlock, Matrix.one_apply]
      simp [Matrix.diagonal_apply, toRealVec, toReal_one]
    show (1 : Mat ℝ n₀ n₀) ∈ (Interval.point I₁).toSet
    rw [← e]
    exact h
  | @linear n m k W b c r _ ih =>
    -- the next layer's input lies in the box `W X + b`, its Jacobian is `W`
    intro X x hx
    have hmem : toRealMat W *ᵥ x + toRealVec b ∈
        (Interval.plus (Interval.mtimes W X) ⟨b, b⟩).materialise.toSet := by
      rw [Interval.materialise_eq]
      exact Interval.plus_outer _ _ (Set.add_mem_add (Interval.mtimes_mem W _ rfl X hx)
        (Interval.mem_point b))
    have h := ih _ _ hmem
    simp only [IntervalChain.sensitivityStack, Real.IntervalChain.sensitivityStack,
      Interval.materialiseMat_eq]
    exact ⟨Interval.matMul_outer _ _ h.1 (Interval.mem_point W), h.2⟩
  | @act n k σE σ'E σ σ' c r hσ hσ' _ ih =>
    -- the Jacobian is the diagonal of the stored derivative, enclosed by `σ'E`
    intro X x hx
    have h := ih _ _ (EnclosesScalar.vec_mem hσ hx)
    have hS := Interval.matMul_outer _ _ h.1
      (Interval.diagonal_mem _ _ _ (EnclosesScalar.vec_mem hσ' hx))
    simp only [IntervalChain.sensitivityStack, Real.IntervalChain.sensitivityStack,
      Interval.materialiseMat_eq]
    exact ⟨hS, .cons ⟨_, rfl, hS⟩ h.2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
