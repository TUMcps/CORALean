module

public import CORALean.NN.Theorems.ReluBoxEnclosureEncloses
public import CORALean.NN.Operations.IntervalChainPropagateBoundsFloat
public import CORALean.NN.Operations.IntervalChainToChain
public import CORALean.NN.Operations.ChainEval
public import CORALean.NN.Theorems.IntervalChainFwdFloatOuter
public import CORALean.NN.Theorems.IntervalChainOfReluLayersFloatEncloses

@[expose] public section

/-!
# `IntervalChain.propagateBounds` bounds the next layer's inputs

Interval propagation bounds the network: the real pass from `(l, u)` holds the value at every
`x` between them, `relu` being monotone and a linear layer mapping the box to the box of center
`W (l + u) / 2 + b` and radius `|W| (u - l) / 2`; the float pass encloses the real one
(`IntervalChain.fwd_outer`). Meeting with bounds that hold keeps the value.

## Inputs
* `n` – width of the ReLU layer
* `L` – the layers after it, up to and including the next ReLU layer's linear map
* `l` – lower bounds of the ReLU layer's inputs
* `u` – upper bounds
* `known` – bounds already known of the next layer's inputs, if any
* `x` – point of `[l, u]`
* `j` – neuron of the next layer

## Hypotheses
* `hl` – `x` lies above `l`
* `hu` – `x` lies below `u`
* `hk` – the value of neuron `j` lies in the known bounds

## Conclusion
* the value of the next layer's inputs lies in the bounds returned
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The real interval pass of a ReLU chain holds the chain's value on the box. -/
private theorem IntervalChain.aux_eval_mem_fwd {n k : ℕ} (c : IntervalChain 𝕋 n k)
    (p : Vec ℝ n × Vec ℝ n) (x : Vec ℝ n) (h1 : ∀ i, p.1 i ≤ x i)
    (h2 : ∀ i, x i ≤ p.2 i) : -- --- CONCL ---
    (∀ j, (c.reluReal.fwd p).1 j ≤ c.reluReal.toChain.eval x j) ∧
      ∀ j, c.reluReal.toChain.eval x j ≤ (c.reluReal.fwd p).2 j := by -- --- PROOF ---
  induction c with
  | nil => exact ⟨h1, h2⟩
  | @linear n m k W b rest ih =>
    -- the linear layer moves `x` at most the radius from the image of the center
    have key : ∀ i, |(toRealMat W *ᵥ x) i - (toRealMat W *ᵥ ((1 / 2 : ℝ) • (p.1 + p.2))) i|
        ≤ ((toRealMat W).map abs *ᵥ ((1 / 2 : ℝ) • (p.2 - p.1))) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have a := h1 j
      have b' := h2 j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [abs_le]
      constructor <;> linarith
    -- so the next box holds the next value
    simp only [IntervalChain.reluReal, Real.IntervalChain.fwd, Real.IntervalChain.toChain,
      Chain.eval]
    refine ih _ _ (fun i => ?_) fun i => ?_
    · have := (abs_le.1 (key i)).1
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
    · have := (abs_le.1 (key i)).2
      simp only [Pi.add_apply]
      linarith
  | act _ _ rest ih =>
    simp only [IntervalChain.reluReal, Real.IntervalChain.fwd, Real.IntervalChain.toChain,
      Chain.eval]
    exact ih _ _ (fun i => max_le_max (h1 i) le_rfl) fun i => max_le_max (h2 i) le_rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.propagateBounds_outer (n : ℕ) (L : List (ReluLayer 𝕋)) (l u : Vec 𝕋 n)
    (known : Option (Vec 𝕋 (IntervalChain.ofReluLayers n L).1 ×
      Vec 𝕋 (IntervalChain.ofReluLayers n L).1))
    (x : Vec ℝ n) (hl : ∀ i, toReal (l i) ≤ x i) (hu : ∀ i, x i ≤ toReal (u i))
    (j : Fin (IntervalChain.ofReluLayers n L).1)
    (hk : ∀ s ∈ known,
      toReal (s.1 j) ≤ (IntervalChain.ofReluLayers n L).2.reluReal.toChain.eval
          (fun i => Real.relu (x i)) j ∧
        (IntervalChain.ofReluLayers n L).2.reluReal.toChain.eval
          (fun i => Real.relu (x i)) j ≤ toReal (s.2 j)) : -- --- CONCL ---
    toReal ((IntervalChain.propagateBounds n L l u known).1 j)
        ≤ (IntervalChain.ofReluLayers n L).2.reluReal.toChain.eval (fun i => Real.relu (x i)) j ∧
      (IntervalChain.ofReluLayers n L).2.reluReal.toChain.eval (fun i => Real.relu (x i)) j
        ≤ toReal ((IntervalChain.propagateBounds n L l u known).2 j) := by -- --- PROOF ---
  -- the chain the definition runs, and the real box `(l, u)`
  set c : IntervalChain 𝕋 n (IntervalChain.ofReluLayers n L).1 :=
    .act reluBoxEnclosure reluDerEnclosure (IntervalChain.ofReluLayers n L).2 with hc
  set p : Vec ℝ n × Vec ℝ n := (toRealVec l, toRealVec u) with hp
  have hf := IntervalChain.fwd_outer (.act reluBoxEnclosure_encloses reluDerEnclosure_encloses
    (IntervalChain.ofReluLayers_encloses n L))
    (Interval.point l, Interval.point u) p (fun _ => ⟨le_rfl, le_rfl⟩) fun _ => ⟨le_rfl, le_rfl⟩
  have hr := IntervalChain.aux_eval_mem_fwd c p x hl hu
  -- its value at `x` is that of the layers at `relu x`
  have hv : c.reluReal.toChain.eval x = (IntervalChain.ofReluLayers n L).2.reluReal.toChain.eval
      (fun i => Real.relu (x i)) := by
    simp only [hc, IntervalChain.reluReal, Real.IntervalChain.toChain, Chain.eval]
  rw [hv] at hr
  -- the two passes chained, then the meet
  have hlo := le_trans (hf.1 j).1 (hr.1 j)
  have hhi := le_trans (hr.2 j) (hf.2 j).2
  cases known with
  | none => exact ⟨hlo, hhi⟩
  | some s =>
    have h := hk s rfl
    simp only [IntervalChain.propagateBounds, toReal_maximum, toReal_minimum]
    exact ⟨max_le hlo h.1, le_min hhi h.2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
