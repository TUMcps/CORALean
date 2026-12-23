module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.CheckReachFloat
public import CORALean.Specification.Theorems.CheckSound
public import CORALean.Specification.Theorems.HoldsOfOuter

@[expose] public section

/-!
# A passed check of a closed loop holds at every time of the run

`checkReachFloat` is sound for any function of time that lies in the set over each step during the
step's window, in the set at its end then, and starts in `X₀`: at every time up to the end of the
run, every specification whose window holds the time holds there.

## Inputs
* `specs` – the specifications
* `δs` – durations of the steps, a list per period
* `X₀` – the set at time `0`
* `Ws` – the sets of every step
* `x` – the run

## Hypotheses
* `h` – the check passed
* `hlen` – every period has a set per duration
* `h0` – the run starts in `X₀`
* `hrun` – the run is in the set over each step and in the set at its end

## Conclusion
* every specification holds at every time of its window up to the end of the run
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The run follows the steps from the time `T` to the time `T'`. -/
private def aux_Follows (x : ℝ → Vec ℝ n) :
    ℚ → ℚ → List (ℚ × ℚ × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) → Prop
  | T, T', [] => T' = T
  | T, T', e :: rest => e.1 = T ∧ (∀ t ∈ Set.Icc (e.1 : ℝ) e.2.1, x t ∈ toSet e.2.2.1) ∧
      x e.2.1 ∈ toSet e.2.2.2 ∧ aux_Follows x e.2.1 T' rest

/-- Two followed lists of steps, one after the other. -/
private theorem aux_follows_append (x : ℝ → Vec ℝ n)
    (l₁ l₂ : List (ℚ × ℚ × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))) (T T' T'' : ℚ)
    (h₁ : aux_Follows x T T' l₁) (h₂ : aux_Follows x T' T'' l₂) : -- --- CONCL ---
    aux_Follows x T T'' (l₁ ++ l₂) := by -- --- PROOF ---
  induction l₁ generalizing T with
  | nil =>
    obtain rfl : T' = T := h₁
    exact h₂
  | cons e rest ih => exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, ih _ h₁.2.2.2⟩

/-- The steps of one period are followed. -/
private theorem aux_follows_period (x : ℝ → Vec ℝ n) (δ : List ℚ)
    (W : List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))) (T : ℚ) (hlen : W.length = δ.length)
    (hrun : ∀ (j : ℕ) (hj : j < W.length),
      (∀ t ∈ Set.Icc ((T + (δ.take j).sum : ℚ) : ℝ) ((T + (δ.take (j + 1)).sum : ℚ) : ℝ),
        x t ∈ toSet W[j].1) ∧
          x ((T + (δ.take (j + 1)).sum : ℚ) : ℝ) ∈ toSet W[j].2) : -- --- CONCL ---
    aux_Follows x T (T + δ.sum) (NeurNetContrSys.step_timedPeriod T δ W) := by -- --- PROOF ---
  induction δ generalizing W T with
  | nil =>
    cases W with
    | nil => simp [NeurNetContrSys.step_timedPeriod, aux_Follows]
    | cons _ _ => simp at hlen
  | cons d δ ih =>
    cases W with
    | nil => simp at hlen
    | cons S W =>
      have h0 := hrun 0 (by simp)
      simp only [List.take_zero, List.sum_nil, add_zero, zero_add, List.take_succ_cons,
        List.sum_cons, List.getElem_cons_zero] at h0
      refine ⟨rfl, h0.1, h0.2, ?_⟩
      rw [List.sum_cons, ← add_assoc]
      refine ih W (T + d) (by simpa using hlen) fun j hj => ?_
      have h := hrun (j + 1) (by simpa using hj)
      simpa only [List.take_succ_cons, List.sum_cons, ← add_assoc, List.getElem_cons_succ] using h

/-- The steps of every period are followed. -/
private theorem aux_follows_timed (x : ℝ → Vec ℝ n) (δs : List (List ℚ))
    (Ws : List (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)))) (T : ℚ)
    (hlen : Ws.map List.length = δs.map List.length)
    (hrun : ∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < δs.length) (j : ℕ) (hj : j < Ws[i].length),
      (∀ t ∈ Set.Icc ((T + ((δs.take i).map List.sum).sum + (δs[i].take j).sum : ℚ) : ℝ)
          ((T + ((δs.take i).map List.sum).sum + (δs[i].take (j + 1)).sum : ℚ) : ℝ),
            x t ∈ toSet Ws[i][j].1) ∧
        x ((T + ((δs.take i).map List.sum).sum + (δs[i].take (j + 1)).sum : ℚ) : ℝ)
          ∈ toSet Ws[i][j].2) : -- --- CONCL ---
    aux_Follows x T (T + (δs.map List.sum).sum) (NeurNetContrSys.step_timed T δs Ws)
      := by -- --- PROOF ---
  induction δs generalizing Ws T with
  | nil =>
    obtain rfl : Ws = [] := by simpa using hlen
    simp [NeurNetContrSys.step_timed, aux_Follows]
  | cons δ δs ih =>
    cases Ws with
    | nil => simp at hlen
    | cons W Ws =>
      simp only [List.map_cons, List.cons.injEq] at hlen
      rw [List.map_cons, List.sum_cons, ← add_assoc]
      refine aux_follows_append x _ _ T (T + δ.sum) _ ?_ (ih Ws (T + δ.sum) hlen.2
        fun i hi hi' j hj => ?_)
      -- the first period
      · refine aux_follows_period x δ W T hlen.1 fun j hj => ?_
        have h := hrun 0 (by simp) (by simp) j (by simpa using hj)
        simpa only [List.take_zero, List.map_nil, List.sum_nil, add_zero,
          List.getElem_cons_zero] using h
      -- a later period starts one period later
      · have h := hrun (i + 1) (by simpa using hi) (by simpa using hi') j (by simpa using hj)
        simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, ← add_assoc,
          List.getElem_cons_succ] using h

/-- A passed check of one set gives the specification at every point of it. -/
private theorem aux_holds_of_check (s : NeurNetContrSys.VerifySpec 𝕋 n)
    (Z : Zonotope (Vec 𝕋 n)) (h : Specification.check s.spec Z = true) (y : Vec ℝ n)
    (hy : y ∈ toSet Z) :
    s.spec.Holds {y} :=
  s.spec.holds_of_outer (Set.singleton_subset_iff.2 hy) (s.spec.check_sound Z h)

/-- One checked step gives the specification at the times of the step inside its window. -/
private theorem aux_holds_step (s : NeurNetContrSys.VerifySpec 𝕋 n) (x : ℝ → Vec ℝ n)
    (t₀ t₁ : ℚ) (P I E : Zonotope (Vec 𝕋 n))
    (hc : NeurNetContrSys.step_checkStep s t₀ t₁ P I E = true)
    (hP : x t₀ ∈ toSet P) (hI : ∀ t ∈ Set.Icc (t₀ : ℝ) t₁, x t ∈ toSet I)
    (hE : x t₁ ∈ toSet E) (t : ℝ) (ht : t ∈ Set.Icc (t₀ : ℝ) t₁)
    (hw : ∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) : -- --- CONCL ---
    s.spec.Holds {x t} := by -- --- PROOF ---
  unfold NeurNetContrSys.step_checkStep at hc
  match hs : s.window with
  | none =>
    rw [hs] at hc
    exact aux_holds_of_check s I hc _ (hI t ht)
  | some (a, b) =>
    have hab := hw a b hs
    have h₁ : a ≤ t₁ := by exact_mod_cast hab.1.trans ht.2
    have h₂ : t₀ ≤ b := by exact_mod_cast ht.1.trans hab.2
    simp only [hs, if_pos (And.intro h₁ h₂)] at hc
    -- an instant at the start, at the end, or the set over the step
    split_ifs at hc with h0 h1
    · have : t = (t₀ : ℝ) := by
        obtain ⟨rfl, rfl⟩ := h0
        exact le_antisymm hab.2 hab.1
      exact this ▸ aux_holds_of_check s P hc _ hP
    · have : t = (t₁ : ℝ) := by
        obtain ⟨rfl, rfl⟩ := h1
        exact le_antisymm hab.2 hab.1
      exact this ▸ aux_holds_of_check s E hc _ hE
    · exact aux_holds_of_check s I hc _ (hI t ht)

/-- The checked steps of a followed run give the specification at every time between. -/
private theorem aux_holds_steps (s : NeurNetContrSys.VerifySpec 𝕋 n) (x : ℝ → Vec ℝ n)
    (steps : List (ℚ × ℚ × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))) (T T' : ℚ)
    (P : Zonotope (Vec 𝕋 n)) (hf : aux_Follows x T T' steps) (hne : steps ≠ [])
    (hP : x T ∈ toSet P) (hc : NeurNetContrSys.step_checkSteps s P steps = true) (t : ℝ)
    (ht : t ∈ Set.Icc (T : ℝ) T')
    (hw : ∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) : -- --- CONCL ---
    s.spec.Holds {x t} := by -- --- PROOF ---
  induction steps generalizing T P with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    obtain ⟨t₀, t₁, I, E⟩ := e
    obtain ⟨rfl, hI, hE, hrest⟩ := hf
    rw [NeurNetContrSys.step_checkSteps, Bool.and_eq_true] at hc
    by_cases hle : t ≤ (t₁ : ℝ)
    · exact aux_holds_step s x _ _ P I E hc.1 hP hI hE t ⟨ht.1, hle⟩ hw
    -- past this step there are further ones
    · have hlt : (t₁ : ℝ) < t := lt_of_not_ge hle
      refine ih t₁ E hrest (fun hnil => ?_) hE hc.2 ⟨hlt.le, ht.2⟩
      rw [hnil] at hrest
      exact hle (by rw [← show T' = t₁ from hrest]; exact ht.2)


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.checkReachFloat_sound (specs : List (NeurNetContrSys.VerifySpec 𝕋 n))
    (δs : List (List ℚ)) (X₀ : Zonotope (Vec 𝕋 n))
    (Ws : List (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))))
    (h : NeurNetContrSys.checkReachFloat specs δs X₀ Ws = true)
    (hlen : Ws.map List.length = δs.map List.length) (x : ℝ → Vec ℝ n) (h0 : x 0 ∈ toSet X₀)
    (hrun : ∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < δs.length) (j : ℕ) (hj : j < Ws[i].length),
      (∀ t ∈ Set.Icc ((((δs.take i).map List.sum).sum + (δs[i].take j).sum : ℚ) : ℝ)
          ((((δs.take i).map List.sum).sum + (δs[i].take (j + 1)).sum : ℚ) : ℝ),
            x t ∈ toSet Ws[i][j].1) ∧
        x ((((δs.take i).map List.sum).sum + (δs[i].take (j + 1)).sum : ℚ) : ℝ)
          ∈ toSet Ws[i][j].2) : -- --- CONCL ---
    ∀ s ∈ specs, ∀ t ∈ Set.Icc (0 : ℝ) ((δs.map List.sum).sum : ℚ),
      (∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) → s.spec.Holds {x t}
      := by -- --- PROOF ---
  intro s hs t ht hw
  rw [NeurNetContrSys.checkReachFloat, Bool.and_eq_true] at h
  obtain ⟨hne, hall⟩ := h
  have hc := List.all_eq_true.1 hall s hs
  rw [Bool.and_eq_true] at hc
  -- the run follows the timed steps from `0`
  have hf := aux_follows_timed x δs Ws 0 hlen (by simpa only [zero_add] using hrun)
  rw [zero_add] at hf
  refine aux_holds_steps s x _ 0 _ X₀ hf (fun hnil => ?_) (by simpa using h0) hc.2 t
    (by simpa using ht) hw
  simp [hnil] at hne

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
