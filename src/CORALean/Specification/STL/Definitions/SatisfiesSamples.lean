module

public import CORALean.Specification.STL.Definitions.Tree

@[expose] public section

/-!
# The semantics of a formula on a sampled trace

A trace of `m` samples with the states `x i` at the increasing times `t i`. `φ` holds at the sample
`i` as at a continuous trace (`STL.Tree.Satisfies`), with the samples as the only times: a window
`[a, b]` reads the samples `j` with `t j - t i ∈ [a, b]`. `IsCovered` says that every window that
the formula opens at the sample `i` ends within the trace, so that no sample is missing.

## Inputs
* `tol` – the tolerance of `next`
* `m` – number of samples
* `x` – states
* `t` – times

## Output
* whether the formula holds at a sample
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n : ℕ}


/-- The sample `j` lies in the window `[a, b]` of the sample `i`. -/
def STL.IsInWindow (m : ℕ) (t : ℕ → ℝ) (a b : ℝ) (i j : ℕ) : Prop :=
  i ≤ j ∧ j < m ∧ a ≤ t j - t i ∧ t j - t i ≤ b

/-- `P U[a,b] Q` at the sample `i`: `Q` at a sample `j` of the window and `P` at all samples from
`i` up to, not at, `j`. -/
def STL.HoldsSampleUntil (m : ℕ) (t : ℕ → ℝ) (a b : ℝ) (P Q : ℕ → Prop) (i : ℕ) : Prop :=
  ∃ j, STL.IsInWindow m t a b i j ∧ Q j ∧ ∀ l, i ≤ l → l < j → P l

/-- `next` reads the sample `k` samples ahead: the first one at the time `a` of the trace, within
the tolerance `tol`. -/
def STL.IsSampleShift (tol : ℝ) (m : ℕ) (t : ℕ → ℝ) (a : ℝ) (k : ℕ) : Prop :=
  k < m ∧ (a ≤ t k - t 0 ∨ |t k - t 0 - a| ≤ tol ∨
      |t k - t 0 - a| ≤ tol * min |t k - t 0| |a|) ∧
    ∀ l < k, ¬ (a ≤ t l - t 0 ∨ |t l - t 0 - a| ≤ tol ∨
      |t l - t 0 - a| ≤ tol * min |t l - t 0| |a|)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The formula holds at the sample `i` of the trace. -/
def STL.Tree.SatisfiesSamples (tol : ℝ) (m : ℕ) (x : ℕ → Fin n → ℝ) (t : ℕ → ℝ) :
    STL.Tree ℝ ℝ n → ℕ → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .cmp op e₁ e₂, i => op.Relates (e₁.eval (x i)) (e₂.eval (x i))
  | .not φ, i => ¬ φ.SatisfiesSamples tol m x t i
  | .and φ ψ, i => φ.SatisfiesSamples tol m x t i ∧ ψ.SatisfiesSamples tol m x t i
  | .or φ ψ, i => φ.SatisfiesSamples tol m x t i ∨ ψ.SatisfiesSamples tol m x t i
  | .until a b φ ψ, i =>
    STL.HoldsSampleUntil m t a b (φ.SatisfiesSamples tol m x t) (ψ.SatisfiesSamples tol m x t) i
  | .release a b φ ψ, i =>
    ¬ STL.HoldsSampleUntil m t a b (fun j => ¬ φ.SatisfiesSamples tol m x t j)
      (fun j => ¬ ψ.SatisfiesSamples tol m x t j) i
  | .finally a b φ, i =>
    STL.HoldsSampleUntil m t a b (fun _ => True) (φ.SatisfiesSamples tol m x t) i
  | .globally a b φ, i =>
    ¬ STL.HoldsSampleUntil m t a b (fun _ => True) (fun j => ¬ φ.SatisfiesSamples tol m x t j) i
  | .next a φ, i =>
    ∃ k, STL.IsSampleShift tol m t a k ∧ i + k < m ∧ φ.SatisfiesSamples tol m x t (i + k)

/-- Every window that the formula opens at the sample `i` ends within the trace. -/
def STL.Tree.IsCovered (tol : ℝ) (m : ℕ) (t : ℕ → ℝ) : STL.Tree ℝ ℝ n → ℕ → Prop
  | .tt, i | .ff, i | .cmp _ _ _, i => i < m
  | .not φ, i => φ.IsCovered tol m t i
  | .and φ ψ, i | .or φ ψ, i => φ.IsCovered tol m t i ∧ ψ.IsCovered tol m t i
  | .until _ b φ ψ, i | .release _ b φ ψ, i =>
    (∃ j, i ≤ j ∧ j < m ∧ b ≤ t j - t i) ∧
      ∀ l, i ≤ l → l < m → t l - t i ≤ b → φ.IsCovered tol m t l ∧ ψ.IsCovered tol m t l
  | .finally _ b φ, i | .globally _ b φ, i =>
    (∃ j, i ≤ j ∧ j < m ∧ b ≤ t j - t i) ∧
      ∀ l, i ≤ l → l < m → t l - t i ≤ b → φ.IsCovered tol m t l
  | .next a φ, i => ∃ k, STL.IsSampleShift tol m t a k ∧ i + k < m ∧ φ.IsCovered tol m t (i + k)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
