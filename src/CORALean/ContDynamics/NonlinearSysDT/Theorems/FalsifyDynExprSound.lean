module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.FalsifyDynExpr
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.MemSimulateDynExpr
public import CORALean.Global.LinProg.Certify.Theorems.RefutesBoxSound

@[expose] public section

/-!
# A falsified run of a discrete-time system violates the specification

The run from `x₀` under the inputs is in the boxes of the simulation, so its output at step `k` is
in the unsafe set or out of the safe one.

## Inputs
* `κ` – depth of the elementary functions
* `f` – trees of the system
* `g` – trees of the output
* `H` – the rows of the specification's set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `x₀` – start state
* `u` – input of every step
* `k` – the step
* `x` – states of the run
* `y` – outputs of the run

## Hypotheses
* `h` – the certificate holds
* `h₀` – the run starts in `x₀`
* `hx` – its steps are those of the system
* `hy` – its outputs are those of the system

## Conclusion
* the output at step `k` violates the specification
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m r : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.falsifyDynExpr_sound {κ : ℕ} {f : Fin n → DynExpr 𝕋}
    {g : Fin r → DynExpr 𝕋} {H : HalfspaceRows 𝕋} {isUnsafe : Bool} {x₀ : Vec 𝕋 n}
    {u : ℕ → Vec 𝕋 m} {k : ℕ}
    (h : NonlinearSysDT.falsifyDynExpr κ f g H isUnsafe x₀ u k = true)
    {x : ℕ → Vec ℝ n} {y : ℕ → Vec ℝ r} (h₀ : x 0 = toRealVec x₀)
    (hx : ∀ k i, x (k + 1) i = (f i).eval (x k) (toRealVec (u k)))
    (hy : ∀ k i, y k i = (g i).eval (x k) (toRealVec (u k))) : -- --- CONCL ---
    if isUnsafe then y k ∈ H.toSet r else y k ∉ H.toSet r := by -- --- PROOF ---
  obtain ⟨L, hL, h⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨b, hb, h⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  refine HalfspaceRows.refutesBox_sound h fun i => ?_
  rw [ToRat.toReal_toRat, ToRat.toReal_toRat]
  exact Interval.mem_vec_iff.mp ((NonlinearSysDT.mem_simulateDynExpr h₀ hx hy L hL).2 k hk).2 i

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
