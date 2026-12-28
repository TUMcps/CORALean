module

public import CORALean.NN.Theorems.InputNeuronOrderFloatOfMem
public import CORALean.NN.Operations.IntervalChainSensitivityFloat
public import CORALean.NN.Operations.IntervalChainSensitivityStack
public import CORALean.NN.Theorems.ScalarEnclosesVecMem
public import CORALean.NN.Definitions.IntervalChainFloatEncloses
public import CORALean.ContSet.Interval.Float.Theorems.MtimesMem
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.DiagonalMem

@[expose] public section

/-!
# The float input order is CORA's order by the backpropagated sensitivity

A list the float `getInputNeuronOrder` returns is the ranking of CORA's `calcSensitivity` matrix,
computed from the stored derivatives. The chain's activations need no smoothness, so ReLU
chains, which `getInputNeuronOrder_eq` leaves out, are covered.

## Inputs
* `c` – float interval chain
* `r` – real interval chain
* `method` – ranking method
* `X` – input box
* `x` – input point
* `inputSize` – image size, if given

## Hypotheses
* `hc` – the float chain stands for the real chain
* `hx` – the point lies in the box

## Conclusion
* a returned list is the ranking by the real backpropagated sensitivity at the point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- CORA's backpropagated Jacobian lies in the float sensitivity box, without smoothness. -/
private theorem aux_sensitivityStack_mem {n k : ℕ} {c : IntervalChain 𝕋 n k}
    {r : Real.IntervalChain n k} (hc : c.Encloses r) : -- --- CONCL ---
    ∀ (X : Interval (Vec 𝕋 n)) (x : Vec ℝ n), x ∈ X.toSet →
      (r.sensitivityStack x).1 ∈ (c.sensitivity X).toSet := by -- --- PROOF ---
  induction hc with
  | @nil n₀ =>
    -- the identity is the point matrix of the stored diagonal of ones
    intro X x _
    set I₁ : Mat 𝕋 n₀ n₀ := diagonalBlock fun _ => one with hI₁
    have h := Interval.mem_point I₁
    have e : (RealImage.realImage I₁ : Mat ℝ n₀ n₀) = 1 := by
      ext i j
      show toReal (I₁ i j) = (1 : Mat ℝ n₀ n₀) i j
      rw [hI₁]
      rw [toReal_diagonalBlock, Matrix.one_apply]
      simp [Matrix.diagonal_apply, toRealVec, toReal_one]
    show (1 : Mat ℝ n₀ n₀) ∈ (Interval.point I₁).toSet
    rw [← e]
    exact h
  | @linear n m k W b c r _ ih =>
    -- the next layer's input lies in the box `W X + b`, its Jacobian is `W`
    intro X x hx
    have hmem : toRealMat W *ᵥ x + toRealVec b ∈
        (Interval.plus (Interval.mtimes W X) ⟨b, b⟩).toSet :=
      Interval.plus_outer _ _ (Set.add_mem_add (Interval.mtimes_mem W _ rfl X hx)
        (Interval.mem_point b))
    exact Interval.matMul_outer _ _ (ih _ _ hmem) (Interval.mem_point W)
  | @act n k σE σ'E σ σ' c r hσ hσ' _ ih =>
    -- the Jacobian takes the diagonal of `σ'`, which the stored enclosure bounds
    intro X x hx
    exact Interval.matMul_outer _ _ (ih _ _ (EnclosesScalar.vec_mem hσ hx))
      (Interval.diagonal_mem _ _ _ (EnclosesScalar.vec_mem hσ' hx))


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.getInputNeuronOrder_backprop {c : IntervalChain 𝕋 n m}
    {r : Real.IntervalChain n m} (hc : c.Encloses r) (method : InputOrderMethod)
    (X : Interval (Vec 𝕋 n)) {x : Vec ℝ n} (hx : x ∈ X.toSet)
    (inputSize : Option (ℕ × ℕ × ℕ)) : -- --- CONCL ---
    ∀ L ∈ c.getInputNeuronOrder method X inputSize,
      inputOrderBy (r.sensitivityStack x).1 method inputSize = L := by -- --- PROOF ---
  exact IntervalChain.getInputNeuronOrder_of_mem method X
    (aux_sensitivityStack_mem hc X x hx) inputSize

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
