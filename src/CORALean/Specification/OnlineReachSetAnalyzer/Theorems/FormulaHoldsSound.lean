module

public import CORALean.Specification.OnlineReachSetAnalyzer.Definitions.FormulaSatisfies

@[expose] public section

/-!
# A verdict on sound signals holds of the trace

Where the signals of the propositions are sound for a trace, a formula that is true on the signals
is satisfied by the trace, and one that is false on them is violated ([1, Sec. 2.2]).

## Inputs
* `P` – predicate of each label
* `ξ` – trace
* `φ` – formula
* `v` – truth value claimed for the formula
* `t` – time

## Hypotheses
* `hs` – the signals are sound for the trace
* `h` – the formula has the value at the time on the signals

## Conclusion
* the trace satisfies the formula exactly if the value is true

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem OnlineReachSetAnalyzer.Formula.satisfies_iff_of_holds (P : String → X → Prop) (ξ : ℝ → X)
    (φ : OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene)) (hs : φ.IsSoundFor P ξ)
    (v : Bool) (t : ℝ) (h : φ.Holds v t) : -- --- CONCL ---
    φ.Satisfies P ξ t ↔ v = true := by -- --- PROOF ---
  induction φ generalizing v t with
  | tt => simpa [Satisfies, Holds] using h.symm
  | ff => simpa [Satisfies, Holds] using h.symm
  | ap l s => exact hs v t h
  | not φ ih =>
    have := ih hs (!v) t (by simpa [Holds] using h)
    cases v <;> simp_all [Satisfies]
  | and φ ψ ih₁ ih₂ =>
    cases v
    -- false: one operand is false
    · rcases (show φ.Holds false t ∨ ψ.Holds false t from h) with h | h
      · simpa [Satisfies] using fun hφ => absurd ((ih₁ hs.1 _ _ h).1 hφ) (by simp)
      · simpa [Satisfies] using fun _ => by simpa using (ih₂ hs.2 _ _ h).not
    -- true: both are true
    · have h : φ.Holds true t ∧ ψ.Holds true t := h
      simpa [Satisfies] using ⟨(ih₁ hs.1 _ _ h.1).2 rfl, (ih₂ hs.2 _ _ h.2).2 rfl⟩
  | or φ ψ ih₁ ih₂ =>
    cases v
    · have h : φ.Holds false t ∧ ψ.Holds false t := h
      simp [Satisfies, ih₁ hs.1 _ _ h.1, ih₂ hs.2 _ _ h.2]
    · rcases (show φ.Holds true t ∨ ψ.Holds true t from h) with h | h
      · simp [Satisfies, ih₁ hs.1 _ _ h]
      · simp [Satisfies, ih₂ hs.2 _ _ h]
  | «until» I φ ψ ih₁ ih₂ =>
    cases v
    -- false: at every time of the window the witness or an earlier left operand is false
    · simp only [Bool.false_eq_true, iff_false]
      rintro ⟨t', hI, hψ, hφ⟩
      rcases (show ∀ t', t' - t ∈ I.set → ψ.Holds false t' ∨
          ∃ x, t ≤ x ∧ x < t' ∧ φ.Holds false x from h) t' hI with h' | ⟨x, h1, h2, h'⟩
      · exact absurd ((ih₂ hs.2 _ _ h').1 hψ) (by simp)
      · exact absurd ((ih₁ hs.1 _ _ h').1 (hφ x h1 h2)) (by simp)
    -- true: the witness of the signals is one of the trace
    · simp only [iff_true]
      obtain ⟨t', hI, hψ, hφ⟩ := (show ∃ t', t' - t ∈ I.set ∧ ψ.Holds true t' ∧
          ∀ x, t ≤ x → x < t' → φ.Holds true x from h)
      exact ⟨t', hI, (ih₂ hs.2 _ _ hψ).2 rfl,
        fun x h1 h2 => (ih₁ hs.1 _ _ (hφ x h1 h2)).2 rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
