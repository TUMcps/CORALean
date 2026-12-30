module

public import CORALean.Specification.OnlineReachSetAnalyzer.Definitions.Formula
public import CORALean.Specification.FiniteSignal.FiniteSignal
public import CORALean.Specification.Kleene.Operations.Basic

@[expose] public section

/-!
# A formula is true or false at a time on the signals of its propositions

The three-valued semantics of [1, Sec. 2.2] with the half-open until: a proposition has the value
of the cell of the time (the last value after the duration), the connectives are Kleene's, and
`φ U[I] ψ` is true if `ψ` is true at a `t'` with `t' - t ∈ I` and `φ` true on `[t, t')`, false if
at every such `t'` `ψ` is false or `φ` false somewhere on `[t, t')`.

## Inputs
* none

## Output
* the formula is true (`v`) or false (not `v`) at the time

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The formula has the value `v` at the time `t`. -/
def OnlineReachSetAnalyzer.Formula.Holds :
    Bool → OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene) → ℝ → Prop
  | v, .tt, _ => v = true
  | v, .ff, _ => v = false
  | v, .ap _ s, t =>
    (((s.time.zip s.value).find? (fun c => decide (t < toReal c.1))).map Prod.snd).getD
      (s.value.getLast?.getD Kleene.uu) = Kleene.fromBool v
  | v, .not φ, t => Holds (!v) φ t
  | true, .and φ ψ, t => Holds true φ t ∧ Holds true ψ t
  | false, .and φ ψ, t => Holds false φ t ∨ Holds false ψ t
  | true, .or φ ψ, t => Holds true φ t ∨ Holds true ψ t
  | false, .or φ ψ, t => Holds false φ t ∧ Holds false ψ t
  | true, .until I φ ψ, t => ∃ t', t' - t ∈ I.set ∧ Holds true ψ t' ∧
      ∀ x, t ≤ x → x < t' → Holds true φ x
  | false, .until I φ ψ, t => ∀ t', t' - t ∈ I.set → Holds false ψ t' ∨
      ∃ x, t ≤ x ∧ x < t' ∧ Holds false φ x

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
