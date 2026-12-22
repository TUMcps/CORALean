module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.HybridDynamics.Operations.FlowTubeFloat
public import CORALean.HybridDynamics.Theorems.StepTimeFloatMem

@[expose] public section

/-!
# `flowTubeFloat` holds the flows if its steps do

The windows are a tube of the flows (`IsFlowTube`): the set over a step holds every flow from the
start set during the step, the set at its end holds it there, and no stay in the invariant up to the
horizon ends outside of the windows, the last shorter step included. The steps may stop at a set
that `exit` certifies to miss the invariant, since the flow is in that set from the start of the
step on. What a state encloses is left to the caller, a statement `Encl a s` that every step keeps.

## Inputs
* `Flow` – the flows `x` on `[0, T]`
* `inv` – invariant
* `step` – full step from a state
* `last` – step of a given length from a state
* `exit` – test after which the stay ends
* `Δt` – float step size
* `H` – horizon
* `X₀` – start set
* `fuel` – number of steps at most
* `s₀` – start state
* `Encl` – what the state encloses at a time

## Hypotheses
* `hΔ` – the step size is positive
* `hstep` – from a state that encloses the flows at `a`, a full step holds them on `[a, a + Δt]`,
  and its state encloses them at `a + Δt`
* `hlast` – from such a state, a step of length `h` holds them on `[a, a + h]`, and `h` is positive
* `hexit` – a set for which the test holds misses the invariant
* `h₀` – the start state encloses the flows at `0`

## Conclusion
* the windows are a tube of the flows from the start set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike

variable {S σ 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ} [ContSetLike S (Vec ℝ n)]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The two sets of a step on `[a, a']` hold the flows from `X₀`. -/
private def aux_holds (Flow : ℝ → (ℝ → Vec ℝ n) → Prop) (X₀ : Set (Vec ℝ n)) (a a' : ℝ)
    (o : S × S) : Prop :=
  ∀ T x, Flow T x → x 0 ∈ X₀ → (∀ t ∈ Set.Icc a a', t ≤ T → x t ∈ toSet o.1) ∧
    (a' ≤ T → x a' ∈ toSet o.2)

/-- One window on `[a, a']` is a tube if no stay goes on after it. -/
private theorem aux_single
    {Flow : ℝ → (ℝ → Vec ℝ n) → Prop} {inv X₀ : Set (Vec ℝ n)} {H a a' : ℝ} (haa : a ≤ a')
    {w : FlowWindow S 𝕋}
    (hw : ∀ T x, Flow T x → x 0 ∈ X₀ → (∀ t ∈ Set.Icc a a', t ≤ T → x t ∈ toSet w.set) ∧
      (a' ≤ T → x a' ∈ toSet w.stop))
    (ht : toReal w.startDown ≤ a ∧ a ≤ toReal w.startUp ∧ toReal w.stopDown ≤ a' ∧
      ∀ t ≤ a', t ≤ H → t ≤ toReal w.stopUp)
    (hc : ∀ T x, Flow T x → x 0 ∈ X₀ → a < T → T ≤ H → (∀ t ∈ Set.Icc 0 T, x t ∈ inv) →
      T ≤ a') :
    IsFlowTubeAt Flow inv H X₀ a [w] (fun i => if i = 0 then a else a') where
  start := by simp
  mono := monotone_nat_of_le_succ fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using haa
    · simp [hi.ne']
  over i hi T x hx h₀ t ht' htT := by
    obtain rfl : i = 0 := by simpa using hi
    exact (hw T x hx h₀).1 t (by simpa using ht') htT
  -- the end, the bounds of the times, the window of the end
  stop i hi T x hx h₀ hT := by
    obtain rfl : i = 0 := by simpa using hi
    simpa using (hw T x hx h₀).2 (by simpa using hT)
  times i hi := by
    obtain rfl : i = 0 := by simpa using hi
    simpa using ht
  cover T x hx h₀ haT hTH hinv := ⟨0, by simp, by simpa using haT.le, by
    simpa using hc T x hx h₀ haT hTH hinv⟩

/-- A window on `[a, a']` before a tube from `a'` on is a tube from `a` on. -/
private theorem aux_cons
    {Flow : ℝ → (ℝ → Vec ℝ n) → Prop} {inv X₀ : Set (Vec ℝ n)} {H a a' : ℝ} (haa : a ≤ a')
    {w : FlowWindow S 𝕋} {ws : List (FlowWindow S 𝕋)} {B : ℕ → ℝ}
    (hw : ∀ T x, Flow T x → x 0 ∈ X₀ → (∀ t ∈ Set.Icc a a', t ≤ T → x t ∈ toSet w.set) ∧
      (a' ≤ T → x a' ∈ toSet w.stop))
    (ht : toReal w.startDown ≤ a ∧ a ≤ toReal w.startUp ∧ toReal w.stopDown ≤ a' ∧
      ∀ t ≤ a', t ≤ H → t ≤ toReal w.stopUp)
    (hB : IsFlowTubeAt Flow inv H X₀ a' ws B) :
    IsFlowTubeAt Flow inv H X₀ a (w :: ws) (fun i => if i = 0 then a else B (i - 1)) where
  start := by simp
  mono := monotone_nat_of_le_succ fun i => by
    rcases i with _ | i
    · simpa [hB.start] using haa
    · simpa using hB.mono (Nat.le_succ i)
  -- the first window, then those of the tube
  over i hi T x hx h₀ t ht' htT := by
    rcases i with _ | i
    · exact (hw T x hx h₀).1 t (by simpa [hB.start] using ht') htT
    · exact hB.over i (by simpa using hi) T x hx h₀ t (by simpa using ht') htT
  stop i hi T x hx h₀ hT := by
    rcases i with _ | i
    · have := (hw T x hx h₀).2 (by simpa [hB.start] using hT)
      simpa [hB.start] using this
    · simpa using hB.stop i (by simpa using hi) T x hx h₀ (by simpa using hT)
  -- the bounds of the times, then the window of the end
  times i hi := by
    rcases i with _ | i
    · simpa [hB.start] using ht
    · simpa using hB.times i (by simpa using hi)
  cover T x hx h₀ haT hTH hinv := by
    rcases le_or_gt T a' with h | h
    · exact ⟨0, by simp, by simpa using haT.le, by simpa [hB.start] using h⟩
    · obtain ⟨i, hi, hT⟩ := hB.cover T x hx h₀ h hTH hinv
      exact ⟨i + 1, by simpa using hi, by simpa using hT⟩


/-- The steps from a state at `k Δt` that encloses the flows are a tube from there. -/
private theorem aux_loop {Flow : ℝ → (ℝ → Vec ℝ n) → Prop} {inv X₀ : Set (Vec ℝ n)}
    {step : σ → Option ((S × S) × σ)} {last : 𝕋 → σ → Option (S × S)} {exit : S → Bool} {Δt H : 𝕋}
    {Encl : ℝ → σ → Prop} (hΔ : 0 < toReal Δt)
    (hstep : ∀ a s o s', 0 ≤ a → Encl a s → step s = some (o, s') →
      Encl (a + toReal Δt) s' ∧ aux_holds Flow X₀ a (a + toReal Δt) o)
    (hlast : ∀ a s h o, 0 ≤ a → Encl a s → last h s = some o →
      0 < toReal h ∧ aux_holds Flow X₀ a (a + toReal h) o)
    (hexit : ∀ R, exit R = true → Disjoint (toSet R) inv) (f k : ℕ) (s : σ)
    (hs : Encl (k * toReal Δt) s) : -- --- CONCL ---
    ∀ ws, step_flowTubeLoop step last exit Δt H f k s = some ws →
      ∃ B, IsFlowTubeAt Flow inv (toReal H) X₀ (k * toReal Δt) ws B := by -- --- PROOF ---
  induction f generalizing k s with
  | zero => intro ws h; simp [step_flowTubeLoop] at h
  | succ f ih =>
    intro ws h
    have ha : (0 : ℝ) ≤ k * toReal Δt := by positivity
    obtain ⟨hk1, hk2⟩ := stepTimeFloat_mem k hΔ.le
    rw [step_flowTubeLoop] at h
    dsimp only at h
    split_ifs at h with h1 h2
    · -- the horizon is reached
      simp only [Option.some.injEq] at h
      subst h
      have := toReal_le_of_le h1
      exact ⟨fun _ => k * toReal Δt, rfl, monotone_const, fun i hi => absurd hi (by simp),
        fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp),
        fun T x _ _ haT hTH _ => absurd haT (by linarith)⟩
    · -- a last shorter step, which ends at the horizon or later
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hpos, hhold⟩ := hlast _ _ _ _ ha hs ho
      have hrest := sub_le_subUp H (stepTimeFloat k Δt).1
      exact ⟨_, aux_single (a := k * toReal Δt)
        (a' := k * toReal Δt + toReal (subUp H (stepTimeFloat k Δt).1)) (by linarith) hhold
        ⟨hk1, hk2, by dsimp only; linarith, fun t _ ht => ht⟩ fun T x _ _ _ hTH _ => by linarith⟩
    · -- a full step
      split at h
      · simp at h
      rename_i o s' ho
      obtain ⟨hs', hhold⟩ := hstep _ _ _ _ ha hs ho
      have hsucc : (k : ℝ) * toReal Δt + toReal Δt = ((k + 1 : ℕ) : ℝ) * toReal Δt := by
        push_cast; ring
      rw [hsucc] at hs' hhold
      obtain ⟨hk3, hk4⟩ := stepTimeFloat_mem (k + 1) hΔ.le
      have hle : (k : ℝ) * toReal Δt ≤ ((k + 1 : ℕ) : ℝ) * toReal Δt := by linarith
      split_ifs at h with h3
      · -- the set misses the invariant: no stay is longer
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨_, aux_single hle hhold ⟨hk1, hk2, hk3, fun t ht _ => ht.trans hk4⟩
          fun T x hx h₀ haT _ hinv => ?_⟩
        exact absurd (hinv _ ⟨ha, haT.le⟩) (Set.disjoint_left.mp (hexit _ h3)
          ((hhold T x hx h₀).1 _ ⟨le_rfl, hle⟩ haT.le))
      · -- the rest of the steps
        obtain ⟨ws', hws', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨B, hB⟩ := ih (k + 1) s' hs' ws' hws'
        exact ⟨_, aux_cons hle hhold ⟨hk1, hk2, hk3, fun t ht _ => ht.trans hk4⟩ hB⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- The windows are a tube of the flows from `X₀` up to the horizon `H`. -/
theorem flowTubeFloat_outer {Flow : ℝ → (ℝ → Vec ℝ n) → Prop} {inv : Set (Vec ℝ n)}
    {step : σ → Option ((S × S) × σ)} {last : 𝕋 → σ → Option (S × S)} {exit : S → Bool} {Δt H : 𝕋}
    {X₀ : S} {fuel : ℕ} {s₀ : σ} (Encl : ℝ → σ → Prop) (hΔ : 0 < toReal Δt)
    (hstep : ∀ a s o s', 0 ≤ a → Encl a s → step s = some (o, s') →
      Encl (a + toReal Δt) s' ∧ ∀ T x, Flow T x → x 0 ∈ toSet X₀ →
        (∀ t ∈ Set.Icc a (a + toReal Δt), t ≤ T → x t ∈ toSet o.1) ∧
          (a + toReal Δt ≤ T → x (a + toReal Δt) ∈ toSet o.2))
    (hlast : ∀ a s h o, 0 ≤ a → Encl a s → last h s = some o →
      0 < toReal h ∧ ∀ T x, Flow T x → x 0 ∈ toSet X₀ →
        (∀ t ∈ Set.Icc a (a + toReal h), t ≤ T → x t ∈ toSet o.1) ∧
          (a + toReal h ≤ T → x (a + toReal h) ∈ toSet o.2))
    (hexit : ∀ R, exit R = true → Disjoint (toSet R) inv) (h₀ : Encl 0 s₀) : -- --- CONCL ---
    ∀ ws ∈ flowTubeFloat step last exit Δt H X₀ fuel s₀,
      IsFlowTube Flow inv (toReal H) (toSet X₀) ws := by -- --- PROOF ---
  intro ws h
  rw [Option.mem_def, flowTubeFloat] at h
  have hs₀ : Encl ((0 : ℕ) * toReal Δt) s₀ := by rwa [Nat.cast_zero, zero_mul]
  split at h
  · simp at h
  · -- no step: only the start set
    rename_i hloop
    obtain ⟨B, hB⟩ := aux_loop hΔ hstep hlast hexit _ _ _ hs₀ _ hloop
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨by simp, _, aux_single (le_refl (0 : ℝ)) (fun T x hx h₀ => ⟨fun t ht _ => ?_,
      fun _ => h₀⟩) ⟨toReal_zero.le, toReal_zero.ge, toReal_zero.le, fun t ht _ => ?_⟩
      fun T x hx h₀ hT hTH hinv => ?_⟩
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact h₀
    · rw [toReal_zero]; exact ht
    · obtain ⟨i, hi, -⟩ := hB.cover T x hx h₀ (by simpa using hT) hTH hinv
      simp at hi
  · rename_i ws' hne hloop
    obtain ⟨B, hB⟩ := aux_loop hΔ hstep hlast hexit _ _ _ hs₀ _ hloop
    simp only [Option.some.injEq] at h
    subst h
    rw [Nat.cast_zero, zero_mul] at hB
    exact ⟨List.length_pos_iff.mpr fun h0 => hne h0, B, hB⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
