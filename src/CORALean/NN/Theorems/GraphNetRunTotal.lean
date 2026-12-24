module

public import CORALean.NN.Operations.GraphNetRun

@[expose] public section

/-!
# A network of relaxations sound everywhere runs in its domain

## Inputs
* `k` – the outputs
* `F` – the network
* `X` – the input set

## Hypotheses
* `h` – every activation's relaxations are sound on every box

## Conclusion
* every box of the run lay in its domain
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem GraphNet.aux_total_run {Γ : List ℕ} {k : ℕ} (F : GraphNet 𝕋 Γ k) (h : F.IsTotal)
    (E : GraphEnv 𝒵[𝕋] Γ) (J : GraphEnv (fun m => Option (Interval (Vec 𝕋 m))) Γ)
    (rows : ℕ) : -- --- CONCL ---
    (F.step_run E J rows).2 = true := by -- --- PROOF ---
  induction F generalizing rows with
  | done => rfl
  | layer L rest ih =>
    simp only [GraphNet.step_run, Bool.and_eq_true]
    refine ⟨?_, ih h.2 _ _ _⟩
    have h1 := h.1
    generalize GraphNet.step_box L (J L.src) (GraphNet.step_linear L E rows) = I
    revert h1
    generalize L.act = act
    cases act with
    | identity => exact fun _ => rfl
    | elementwise R slots image dom reads => exact fun h1 => h1 I
    | product => exact fun _ => rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphNet.run_total {k : ℕ} (F : GraphNet 𝕋 [n] k) (X : Zonotope (Vec 𝕋 n))
    (h : F.IsTotal) : (F.run X).2 = true :=
  GraphNet.aux_total_run F h _ _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
