module

public import CORALean.NN.Operations.EvaluateGraph
public import CORALean.NN.Operations.GraphNetInDomain
public import CORALean.NN.Theorems.GraphNetRunContainsAt

@[expose] public section

/-!
# `GraphNet.evaluateGraph` keeps the weights of its input

`GraphNet.run_containsAt` for the last output's zonotope.

## Inputs
* `k` – the output dimension
* `F` – the float network
* `R` – the exact network
* `X` – the input set
* `β` – weights, the input's first
* `x` – a point of it

## Hypotheses
* `h` – `R` has `F`'s weights, and activations that `F`'s enclose
* `hβ` – the weights lie in `[-1, 1]`
* `hx` – `x` is in `X` at `β`
* `hd` – every layer\'s box lay where its relaxations are sound

## Conclusion
* the exact network's output at `x` is in `F.evaluateGraph X` at weights extending `β`
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphNet.evaluateGraph_containsAt {k : ℕ} {F : GraphNet 𝕋 [n] k}
    {R : Real.GraphNet [n] k} (h : F.Images R) (X : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ}
    {x : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1) (hx : X.ContainsAt (fun j => β j.1) x)
    (hd : F.inDomain X = true) :
    X.h ≤ (F.evaluateGraph X).h ∧ ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧ (∀ j < X.h, β' j = β j) ∧
      (F.evaluateGraph X).ContainsAt (fun j => β' j.1)
        (R.eval (GraphEnv.cons x fun i => i.elim0)) :=
  GraphNet.run_containsAt h X hβ hx hd

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
