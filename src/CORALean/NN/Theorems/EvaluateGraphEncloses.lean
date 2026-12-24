module

public import CORALean.NN.Theorems.EvaluateGraphContainsAt
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt

@[expose] public section

/-!
# `GraphNet.evaluateGraph` encloses the graph network

The exact network's last output lies in the zonotope `evaluateGraph` computes: a point of the
input set lies in it at some weights in `[-1, 1]`, extended by zero, and
`GraphNet.evaluateGraph_containsAt` carries them through the layers.

## Inputs
* `k` – the output dimension
* `F` – the float network
* `R` – the exact network
* `X` – the input set
* `x` – a point of it

## Hypotheses
* `h` – `R` has `F`'s weights, and activations that `F`'s enclose
* `hx` – `x` is in `X`
* `hd` – every layer\'s box lay where its relaxations are sound

## Conclusion
* the exact network's output at `x` is in `F.evaluateGraph X`
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphNet.evaluateGraph_encloses {k : ℕ} {F : GraphNet 𝕋 [n] k} {R : Real.GraphNet [n] k}
    (h : F.Images R) (X : Zonotope (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : x ∈ X.toSet) (hd : F.inDomain X = true) : -- --- CONCL ---
    R.eval (GraphEnv.cons x fun i => i.elim0) ∈ (F.evaluateGraph X).toSet := by -- --- PROOF ---
  obtain ⟨γ, hγ⟩ := Zonotope.mem_toSet_iff_containsAt.mp hx
  -- the input's weights, zero beyond its generators
  let β : ℕ → ℝ := fun j => if hj : j < X.h then γ ⟨j, hj⟩ else 0
  have hβ : ∀ j, |β j| ≤ 1 := fun j => by
    simp only [β]
    split_ifs
    · exact hγ.1 _
    · simp
  have hX : X.ContainsAt (fun j => β j.1) x := by
    have e : (fun j : Fin X.h => β j.1) = γ := funext fun j => by simp [β, j.2]
    rw [e]
    exact hγ
  obtain ⟨-, β', -, -, hmem⟩ := GraphNet.evaluateGraph_containsAt h X hβ hX hd
  exact Zonotope.mem_toSet_iff_containsAt.mpr ⟨_, hmem⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
