module

public import CORALean.Specification.OnlineReachSetAnalyzer.Definitions.FormulaHolds

@[expose] public section

/-!
# A trace satisfies a formula of the online analyzer

The half-open `until` of [1, Sec. 2.2] on a trace, a proposition read by the predicate of its
label, and whether the signals of the propositions are sound for a trace.

## Inputs
* `P` – predicate of each label
* `ξ` – trace

## Output
* `Satisfies`: the trace satisfies the formula at the time; `IsSoundFor`: where a signal has a
  value, the predicate has it on the trace

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 X : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The trace satisfies the formula at the time `t`. -/
def OnlineReachSetAnalyzer.Formula.Satisfies (P : String → X → Prop) (ξ : ℝ → X) :
    OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene) → ℝ → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .ap l _, t => P l (ξ t)
  | .not φ, t => ¬ Satisfies P ξ φ t
  | .and φ ψ, t => Satisfies P ξ φ t ∧ Satisfies P ξ ψ t
  | .or φ ψ, t => Satisfies P ξ φ t ∨ Satisfies P ξ ψ t
  | .until I φ ψ, t => ∃ t', t' - t ∈ I.set ∧ Satisfies P ξ ψ t' ∧
      ∀ x, t ≤ x → x < t' → Satisfies P ξ φ x

/-- The signal of every proposition is sound for the trace. -/
def OnlineReachSetAnalyzer.Formula.IsSoundFor (P : String → X → Prop) (ξ : ℝ → X) :
    OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene) → Prop
  | .tt | .ff => True
  | .ap l s => ∀ (v : Bool) (t : ℝ),
      (OnlineReachSetAnalyzer.Formula.ap (𝕋 := 𝕋) l s).Holds v t → (P l (ξ t) ↔ v = true)
  | .not φ => IsSoundFor P ξ φ
  | .and φ ψ | .or φ ψ | .until _ φ ψ => IsSoundFor P ξ φ ∧ IsSoundFor P ξ ψ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
