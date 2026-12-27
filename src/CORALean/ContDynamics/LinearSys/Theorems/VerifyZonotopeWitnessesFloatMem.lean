module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopeWitnessesFloat
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# Every candidate is an initial point and an input at a time of the horizon

The coefficients of a candidate lie in `[-1, 1]` and its time in `(0, t_f]`, whatever the suggested
exponential and the linear program return: so `c + G b` lies in the initial set, `u_c + G_U β` in
the input set, and the witness check only has the output left to decide.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `S` – float safe or unsafe set
* `t₀` – start of the step
* `t₁` – end of the step
* `tFinal` – horizon
* `ws` – candidates
* `w` – one of them

## Hypotheses
* `h` – the candidates of the step are `ws`
* `hw` – `w` is one of them

## Conclusion
* the time of `w` is positive and within the horizon, its coefficients have a magnitude of at most 1
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k p q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A sign has the magnitude 1. -/
private theorem LinearSys.aux_sign (v : 𝕋) :
    |toReal (if ltStrict v zero then neg one else one : 𝕋)| ≤ 1 := by
  split_ifs <;> simp [toReal_neg, toReal_one]

omit [ToRat 𝕋] in
/-- A clamped value has a magnitude of at most 1. -/
private theorem LinearSys.aux_clamp (v : 𝕋) :
    |toReal (minimum one (maximum (neg one) v))| ≤ 1 := by
  rw [toReal_minimum, toReal_maximum, toReal_neg, toReal_one]
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- The coefficients of the candidates at one time. -/
private theorem LinearSys.aux_candidates (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n)
    (S : LinearSys.VerifySpecSet 𝕋 q) (t : 𝕋) {ws : List (Vec 𝕋 m × Vec 𝕋 p)}
    (h : LinearSys.step_witnessCandidates A c G Bm uc GU C S t = .ok ws) : -- --- CONCL ---
    ∀ w ∈ ws, (∀ j, |toReal (w.1 j)| ≤ 1) ∧ ∀ j, |toReal (w.2 j)| ≤ 1 := by -- --- PROOF ---
  unfold LinearSys.step_witnessCandidates at h
  dsimp only at h
  split at h
  · -- a safe set: signs
    simp only [Except.ok.injEq] at h
    subst h
    intro w hw
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hw
    exact ⟨fun j => LinearSys.aux_sign _, fun j => LinearSys.aux_sign _⟩
  · -- an unsafe set: the clamped point of the program, if there is one
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      intro w hw
      split at hw
      · rw [List.mem_singleton.mp hw]
        exact ⟨fun j => LinearSys.aux_clamp _, fun j => LinearSys.aux_clamp _⟩
      · cases hw


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonotopeWitnessesFloat_mem {A : Mat 𝕋 n n} {c : Vec 𝕋 n} {G : Mat 𝕋 n m}
    {Bm : Mat 𝕋 n k} {uc : Vec 𝕋 k} {GU : Mat 𝕋 k p} {C : Mat 𝕋 q n}
    {S : LinearSys.VerifySpecSet 𝕋 q} {t₀ t₁ tFinal : 𝕋} {ws : List (𝕋 × Vec 𝕋 m × Vec 𝕋 p)}
    (h : LinearSys.verifyZonotopeWitnessesFloat A c G Bm uc GU C S t₀ t₁ tFinal = .ok ws)
    {w : 𝕋 × Vec 𝕋 m × Vec 𝕋 p} (hw : w ∈ ws) : -- --- CONCL ---
    0 < toReal w.1 ∧ toReal w.1 ≤ toReal tFinal ∧ (∀ j, |toReal (w.2.1 j)| ≤ 1) ∧
      ∀ j, |toReal (w.2.2 j)| ≤ 1 := by -- --- PROOF ---
  -- every time tried lies in the horizon
  have htimes : ∀ t ∈ LinearSys.step_witnessTimes t₀ t₁ tFinal,
      0 < toReal t ∧ toReal t ≤ toReal tFinal := by
    intro t ht
    obtain ⟨hmem, hpos⟩ := List.mem_filter.mp ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hmem
    refine ⟨by simpa [toReal_zero] using toReal_lt_of_ltStrict hpos, ?_⟩
    rw [toReal_minimum]
    exact min_le_left _ _
  -- time by time
  unfold LinearSys.verifyZonotopeWitnessesFloat at h
  generalize LinearSys.step_witnessTimes t₀ t₁ tFinal = ts at h htimes
  induction ts generalizing ws with
  | nil =>
    simp only [List.foldr_nil, Except.ok.injEq] at h
    subst h
    cases hw
  | cons t ts ih =>
    rw [List.foldr_cons] at h
    cases hhere : LinearSys.step_witnessCandidates A c G Bm uc GU C S t with
    | error e => simp [hhere, bind, Except.bind] at h
    | ok here =>
      simp only [hhere, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i later hlater
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        -- a candidate of this time or of a later one
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          obtain ⟨h1, h2⟩ := htimes t List.mem_cons_self
          obtain ⟨h3, h4⟩ := LinearSys.aux_candidates A c G Bm uc GU C S t hhere v hv
          exact ⟨h1, h2, h3, h4⟩
        · exact ih hw hlater fun t ht => htimes t (List.mem_cons_of_mem _ ht)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
