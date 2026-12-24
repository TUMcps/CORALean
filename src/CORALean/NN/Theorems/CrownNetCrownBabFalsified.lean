module

public import CORALean.NN.Operations.CrownNetCrownBab

@[expose] public section

/-!
# A counterexample of the branch and bound over ReLU splits comes from its check

## Inputs
* `F` – the chain
* `A` – the rows
* `b` – their offsets
* `x` – the box's center
* `r` – the box's radius
* `o` – the options
* `check` – the check of candidate counterexamples
* `guide` – where the slopes and multipliers come from
* `next` – the neurons split next
* `f` – what the search reports

## Hypotheses
* `h` – the search reports `f`

## Conclusion
* the check returned `f` for some points
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n k K : ℕ} {C : Type}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The search below the root reports only what the check returned. -/
private theorem CrownNet.aux_search (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K)
    (x r : Vec 𝕋 n) (o : CrownBab.Options 𝕋) (check : List (Vector 𝕋 n) → Option C)
    (guide : Option (CrownBab.Guide 𝕋)) (next : Option CrownBab.Branching) {f : C}
    (fuel : ℕ) (stack : List (List (CrownBab.Node 𝕋 n K))) (m c : ℕ) (margin : Option 𝕋)
    (seen : List (List 𝕋))
    (h : (F.step_search A b x r o check guide next fuel stack m c margin seen).1 =
      .falsified f) : -- --- CONCL ---
    ∃ pts, check pts = some f := by -- --- PROOF ---
  induction fuel generalizing stack m c margin seen with
  | zero => cases stack <;> simp [CrownNet.step_search] at h
  | succ fuel ih =>
    cases stack with
    | nil => simp [CrownNet.step_search] at h
    | cons top stack =>
      rw [CrownNet.step_search] at h
      extract_lets children opens nodes closed seen' sorted low at h
      split at h
      · simp at h
      split at h
      · exact ih _ _ _ _ _ h
      split at h
      · -- the corners' check
        rename_i c' hc
        simp only [CrownBab.Verdict.falsified.injEq] at h
        split at hc
        · simp at hc
        · exact ⟨_, h ▸ hc⟩
      · split at h <;> split at h <;> first | exact ih _ _ _ _ _ h | simp at h


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.crownBab_falsified (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K)
    (x r : Vec 𝕋 n) (o : CrownBab.Options 𝕋) (check : List (Vector 𝕋 n) → Option C)
    (guide : Option (CrownBab.Guide 𝕋)) (next : Option CrownBab.Branching) {f : C}
    (h : (F.crownBab A b x r o check guide next).verdict = .falsified f) : -- --- CONCL ---
    ∃ pts, check pts = some f := by -- --- PROOF ---
  unfold CrownNet.crownBab at h
  extract_lets start roots best at h
  split at h
  · simp at h
  · split at h
    · rename_i c hc
      simp only [CrownBab.Verdict.falsified.injEq] at h
      exact ⟨_, h ▸ hc⟩
    · exact CrownNet.aux_search F A b x r o check guide next _ _ _ _ _ _ h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
