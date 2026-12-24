module

public import CORALean.ContDynamics.LinearSys.Definitions.IsFlow
public import CORALean.ContDynamics.LinearSys.Theorems.IsTrajectorySubMemInputReachShift
public import CORALean.ContDynamics.LinearSys.Theorems.IsVerifyZonoInit
public import CORALean.ContDynamics.LinearSys.Theorems.StandardReduceFloatSound
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoLevelAnyFloatSound
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoStepFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoToSetAtAppend
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoToZonotopeContains
public import CORALean.ContSet.ContSet.Theorems.Basic
public import CORALean.ContSet.ZonoBundle.Float.Instances
public import CORALean.ContSet.ZonoBundle.Float.Theorems.OfListExact
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingIfAnyNominal
public import CORALean.HybridDynamics.Operations.LinearTubeFloat
public import CORALean.HybridDynamics.Theorems.FlowTubeFloatOuter

@[expose] public section

/-!
# `LinearSys.tubeFloat` holds the flows of `ẋ = A x + v`

The windows are a tube of the flows (`IsFlowTube`): the set over a step holds every flow from the
start bundle during the step, the set at its end holds it there, and no stay in the invariant up to
the horizon ends outside of the windows, the last shorter step included. Every member of the bundle
is stepped from its own state, which encloses the flow (`LinearSys.verifyZonoStepFloat_sound`), so
the flow is in every member of the window. The steps may stop at a set that `exit` certifies to miss
the invariant, since the flow is in that set from the start of the step on.

## Inputs
* `sys` – linear system
* `V` – float input set in the state space
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `exit` – test after which the stay ends
* `inv` – invariant
* `Δt` – float step size
* `H` – horizon
* `ρ` – order of the varying input's solution
* `X₀` – float start bundle
* `fuel` – number of steps at most

## Hypotheses
* `hexit` – a set for which the test holds misses the invariant

## Conclusion
* the windows are a tube of the flows from the start bundle
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace ContSetLike

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every answer of a successful `mapM` in `Option` comes from an entry. -/
private theorem aux_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ b ∈ l', ∃ a ∈ l, f a = some b
  | [], l', h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hb
  | a :: l, l', h, b, hb => by
    rw [List.mapM_cons] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hc⟩
    · obtain ⟨a', ha', h'⟩ := aux_mapM hbs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- The state `r` of a member at `t` encloses the flows from `x₀`. -/
private def aux_encloses (sys : LinearSys 𝕋 n)
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (s : Vec 𝕋 n) (u₀ : Vec ℝ n) (W : Set (Vec ℝ n))
    (t : ℝ) (x₀ : Vec ℝ n) (r : Σ m, LinearSys.VerifyZonoState 𝕋 n m) : Prop :=
  ∃ (c₀ : Vec ℝ n) (G₀ : Mat ℝ n r.1) (b : Fin r.1 → ℝ), (∀ j, |b j| ≤ 1) ∧ x₀ = c₀ + G₀ *ᵥ b ∧
    sys.IsVerifyZonoInvariant (toRealVec s) c₀ G₀ u₀ W t r.2 ∧
    sys.IsVerifyZonoWeighted cert (toRealVec s) c₀ G₀ u₀ t r.2

/-- The start of a member encloses the flows from its points. -/
private theorem aux_start (sys : LinearSys 𝕋 n)
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (s : Vec 𝕋 n) (u₀ : Vec ℝ n) (W : Set (Vec ℝ n))
    {Z : Zonotope (Vec 𝕋 n)} {x₀ : Vec ℝ n} (hx : x₀ ∈ Z.toSet) : -- --- CONCL ---
    aux_encloses sys cert s u₀ W 0 x₀ (LinearSys.step_tubeStart Z) := by -- --- PROOF ---
  obtain ⟨β, hβ, h⟩ := Zonotope.mem_nominalSet_iff.mp (Zonotope.absorbRoundingIfAny_nominal Z hx)
  unfold LinearSys.step_tubeStart
  rw [Zonotope.materialise_eq]
  obtain ⟨h1, h2⟩ := sys.isVerifyZono_init (toRealVec s) Z.absorbRoundingIfAny.c
    (fun l j => Z.absorbRoundingIfAny.G j l) u₀ W cert
  exact ⟨_, _, β, hβ, by funext i; exact h i, h1, h2⟩

/-- A step of a member holds the flows from `x₀`, and so does the state after it. -/
private theorem aux_member (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)}
    {u0r : Mat ℝ n 1} {Mr : Mat ℝ n p} {L : LinearSys.VerifyZonoLevel 𝕋 n p}
    (hL : sys.IsVerifyZonoLevel (toRealVec s) u0r Mr true L) (count : ℕ) {t : ℝ} {x₀ : Vec ℝ n}
    {r : Σ m, LinearSys.VerifyZonoState 𝕋 n m}
    (hr : aux_encloses sys cert s (fun l => u0r l 0) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) t x₀ r)
    {o} (ho : LinearSys.step_tubeMember s
      (cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat sys.A P L a σ) count L r =
        some o) : -- --- CONCL ---
    aux_encloses sys cert s (fun l => u0r l 0) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1)
      (t + toReal L.Δt) x₀ o.2 ∧
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ toReal L.Δt → ∀ y ∈ sys.inputReach (S := ExactSet)
      ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (t + τ),
      let x := exp ((t + τ) • toRealMat sys.A) *ᵥ x₀
        + Real.MatExp.expIntegral (toRealMat sys.A) (t + τ) *ᵥ (fun l => u0r l 0) + y
      x ∈ o.1.1.toSet ∧ (τ = toReal L.Δt → x ∈ o.1.2.toSet) := by -- --- PROOF ---
  have hI : toRealMat (fun (i j : Fin n) => if i = j then (one : 𝕋) else zero) = 1 := by
    ext i j
    simp only [toRealMat, Matrix.one_apply]
    split_ifs <;> simp [toReal_zero, toReal_one]
  obtain ⟨c₀, G₀, b, hb, rfl, hinv, hwt⟩ := hr
  unfold LinearSys.step_tubeMember at ho
  split at ho
  · simp at ho
  rename_i q hq
  split at ho
  · simp at ho
  rename_i Z Y Ye hsets
  simp only [Option.some.injEq] at ho
  subst ho
  -- the step, then the reduction of the input's solution
  obtain ⟨hinv', hwt', -, hhold⟩ :=
    LinearSys.verifyZonoStepFloat_sound sys hs _ hL hinv cert hwt zero q hq
  refine ⟨⟨c₀, G₀, b, hb, rfl, sys.standardReduceFloat_sound count hinv', hwt'⟩,
    fun τ h0 h1 y hy => ?_⟩
  have h := hhold Z Y Ye hsets b hb τ h0 h1 y hy
  have hs := fun T : LinearSys.VerifyZono 𝕋 n =>
    LinearSys.VerifyZono.toSetAt_append_subset T [] (b' := List.ofFn b)
      (by simpa [List.mem_ofFn] using hb)
  have := And.intro (hs _ h.1) fun hτ => hs _ (h.2 hτ)
  simp only [hI, Matrix.one_mulVec] at this
  exact ⟨LinearSys.VerifyZono.zonotope_contains _ this.1,
    fun hτ => LinearSys.VerifyZono.zonotope_contains _ (this.2 hτ)⟩

/-- A flow is the free motion, the constant input's share and the varying input's. -/
private theorem aux_split (sys : LinearSys 𝕋 n) {V : Zonotope (Vec 𝕋 n)} {T : ℝ} {x : ℝ → Vec ℝ n}
    (hx : sys.IsFlow V.toSet T x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : -- --- CONCL ---
    ∃ y ∈ sys.inputReach (S := ExactSet) ((fun β =>
        (toRealMat (fun i j => V.absorbRoundingIfAny.G j i) : Mat ℝ n _) *ᵥ β) '' Set.Icc (-1) 1) t,
      x t = exp (t • toRealMat sys.A) *ᵥ x 0 + Real.MatExp.expIntegral (toRealMat sys.A) t *ᵥ
        toRealVec V.absorbRoundingIfAny.c + y := by -- --- PROOF ---
  obtain ⟨v, traj⟩ := hx
  set M : Mat ℝ n V.absorbRoundingIfAny.h := toRealMat (fun i j => V.absorbRoundingIfAny.G j i)
  have hW : Bornology.IsBounded ((fun β => M *ᵥ β) '' Set.Icc (-1) 1) :=
    (isCompact_Icc.image (Matrix.mulVecLin M).continuous_of_finiteDimensional).isBounded
  have hVW : ∀ w ∈ V.toSet, w - toRealVec V.absorbRoundingIfAny.c ∈
      (fun β => M *ᵥ β) '' Set.Icc (-1) 1 := by
    intro w hw
    obtain ⟨β, hβ, h⟩ := Zonotope.mem_nominalSet_iff.mp (Zonotope.absorbRoundingIfAny_nominal V hw)
    refine ⟨β, ⟨fun j => (abs_le.mp (hβ j)).1, fun j => (abs_le.mp (hβ j)).2⟩, ?_⟩
    funext i
    rw [Pi.sub_apply, h i]
    show _ = toReal _ + _ - toReal _
    rw [add_sub_cancel_left]
    rfl
  exact ⟨_, traj.sub_mem_inputReach_shift _ hVW (CompactSet.isBounded_toSet V) hW ht,
    (add_sub_cancel _ _).symm⟩


/-- The window of a step from the states at `a` holds the flows on `[a, a + Δt]`. -/
private theorem aux_window (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)}
    {V : Zonotope (Vec 𝕋 n)} {L : LinearSys.VerifyZonoLevel 𝕋 n V.absorbRoundingIfAny.h}
    (hL : sys.IsVerifyZonoLevel (toRealVec s) (fun i _ => toReal (V.absorbRoundingIfAny.c i))
      (toRealMat fun i j => V.absorbRoundingIfAny.G j i) true L) (count : ℕ) {a : ℝ} (ha : 0 ≤ a)
    {X₀ : Set (Vec ℝ n)} {rs : List (Σ m, LinearSys.VerifyZonoState 𝕋 n m)}
    (hrs : ∀ x₀ ∈ X₀, ∀ r ∈ rs, aux_encloses sys cert s (toRealVec V.absorbRoundingIfAny.c)
      ((fun β => (toRealMat (fun i j => V.absorbRoundingIfAny.G j i) : Mat ℝ n _) *ᵥ β) ''
        Set.Icc (-1) 1) a x₀ r) {w}
    (hw : LinearSys.step_tubeWindow s
      (cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat sys.A P L a σ) count L rs =
        some w) : -- --- CONCL ---
    (∀ x₀ ∈ X₀, ∀ r ∈ w.2, aux_encloses sys cert s (toRealVec V.absorbRoundingIfAny.c)
      ((fun β => (toRealMat (fun i j => V.absorbRoundingIfAny.G j i) : Mat ℝ n _) *ᵥ β) ''
        Set.Icc (-1) 1) (a + toReal L.Δt) x₀ r) ∧
    ∀ T x, sys.IsFlow V.toSet T x → x 0 ∈ X₀ →
      (∀ t ∈ Set.Icc a (a + toReal L.Δt), t ≤ T → x t ∈ w.1.1.toSet) ∧
        (a + toReal L.Δt ≤ T → x (a + toReal L.Δt) ∈ w.1.2.toSet) := by -- --- PROOF ---
  unfold LinearSys.step_tubeWindow at hw
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hΔ : 0 < toReal L.Δt := hL.1
  refine ⟨fun x₀ hx₀ r hr => ?_, fun T x hx h₀ => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
    obtain ⟨r, hr, hro⟩ := aux_mapM hout o ho
    exact (aux_member sys hs hL count (hrs x₀ hx₀ r hr) hro).1
  · -- the flow at a time of the step, in the sets of every member
    have key : ∀ t ∈ Set.Icc a (a + toReal L.Δt), t ≤ T → ∀ o ∈ out, x t ∈ o.1.1.toSet ∧
        (t = a + toReal L.Δt → x t ∈ o.1.2.toSet) := by
      intro t ht htT o ho
      obtain ⟨r, hr, hro⟩ := aux_mapM hout o ho
      obtain ⟨y, hy, hxt⟩ := aux_split sys hx ⟨ha.trans ht.1, htT⟩
      have h := (aux_member sys hs hL count (hrs _ h₀ r hr) hro).2 (t - a)
        (by linarith [ht.1]) (by linarith [ht.2]) y (by rw [add_sub_cancel]; exact hy)
      simp only [add_sub_cancel] at h
      rw [hxt]
      exact ⟨h.1, fun hte => h.2 (by linarith)⟩
    refine ⟨fun t ht htT => (ZonoBundle.mem_ofList_iff _).mpr fun Z hZ => ?_,
      fun hT => (ZonoBundle.mem_ofList_iff _).mpr fun Z hZ => ?_⟩
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hZ
      exact (key t ht htT o ho).1
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hZ
      exact (key _ ⟨by linarith, le_rfl⟩ hT o ho).2 rfl


-- =======================================  MAIN THEOREM  ======================================= --

/-- The windows are a tube of the flows of `ẋ = A x + v`, `v ∈ V`, from the bundle `X₀`, up to the
horizon `H`. -/
theorem LinearSys.tubeFloat_outer (sys : LinearSys 𝕋 n) {V : Zonotope (Vec 𝕋 n)}
    {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)} {speed : Bool}
    {exit : ZonoBundle (Vec 𝕋 n) → Bool} {inv : Set (Vec ℝ n)}
    (hexit : ∀ R, exit R = true → Disjoint R.toSet inv) {Δt H : 𝕋} {ρ : ℕ}
    {X₀ : ZonoBundle (Vec 𝕋 n)} {fuel : ℕ} : -- --- CONCL ---
    ∀ ws ∈ LinearSys.tubeFloat sys.A V cert speed exit Δt ρ H X₀ fuel,
      IsFlowTube (sys.IsFlow V.toSet) inv (toReal H) X₀.toSet ws := by -- --- PROOF ---
  intro ws h
  rw [Option.mem_def, LinearSys.tubeFloat] at h
  rw [Zonotope.materialise_eq] at h
  dsimp only at h
  split_ifs at h with hsc
  have hsc' : ∀ i, ltStrict FloatOps.zero ((MatExp.balanceScalesFloat sys.A).sup i) = true := by
    simpa using hsc
  have hs : ∀ i, 0 < toReal ((MatExp.balanceScalesFloat sys.A).sup i) := fun i => by
    have := toReal_lt_of_ltStrict (hsc' i)
    rwa [toReal_zero] at this
  split at h
  · simp at h
  rename_i L hL
  -- the enclosures of any step size
  have hlevel := fun (h' : 𝕋) L' (hL' : LinearSys.verifyZonoLevelAnyFloat sys.A
      ((MatExp.balanceScalesFloat sys.A).sup) (Interval.point fun i _ => V.absorbRoundingIfAny.c i)
      (Interval.point fun i j => V.absorbRoundingIfAny.G j i) h' true speed = some L') =>
    LinearSys.verifyZonoLevelAnyFloat_sound sys hs
      (u0r := fun i _ => toReal (V.absorbRoundingIfAny.c i)) (Interval.mem_point _)
      (Mr := toRealMat fun i j => V.absorbRoundingIfAny.G j i) (Interval.mem_point _) h' true speed
      L' hL'
  obtain ⟨hLΔ, hLs⟩ := hlevel _ _ hL
  -- the states enclose the flows from every point of the start bundle
  refine flowTubeFloat_outer (inv := inv) (fun a rs => ∀ x₀ ∈ X₀.toSet, ∀ r ∈ rs, aux_encloses sys
    cert ((MatExp.balanceScalesFloat sys.A).sup) (toRealVec V.absorbRoundingIfAny.c)
    ((fun β => (toRealMat (fun i j => V.absorbRoundingIfAny.G j i) : Mat ℝ n _) *ᵥ β) ''
      Set.Icc (-1) 1) a x₀ r) (by rw [← hLΔ]; exact hLs.1) ?_ ?_ hexit ?_ ws h
  · intro a rs o rs' ha hrs ho
    have := aux_window sys hs hLs _ ha hrs ho
    rwa [hLΔ] at this
  · -- a last shorter step
    intro a rs h' o ha hrs ho
    obtain ⟨L', hL', ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ho
    obtain ⟨hLΔ', hLs'⟩ := hlevel _ _ hL'
    have := (aux_window sys hs hLs' _ ha hrs hw).2
    rw [hLΔ'] at this
    exact ⟨by rw [← hLΔ']; exact hLs'.1, this⟩
  · -- the start states
    intro x₀ hx₀ r hr
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hZ
    exact aux_start sys _ _ _ _ (SetIntersection.mem_toSet_ofFn.mp hx₀ i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
