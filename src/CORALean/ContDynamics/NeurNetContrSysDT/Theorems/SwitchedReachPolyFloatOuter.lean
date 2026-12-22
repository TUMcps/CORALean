module

public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ControlNetEnclosePolyTracks
public import CORALean.ContDynamics.NeurNetContrSysDT.Operations.SwitchedReachPolyFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffContainsAt
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.OfIndepOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The switched loop on polynomial zonotopes encloses every run

Every run from a state of `R` and the advisory `i` takes the advisories `reachPolyFloat` returns,
and its states are in the returned sets. A score's enclosure separates the winner from every other
advisory, so no other one has a largest score; the box of the state set decides the compliance where
it says so, and where it does not both actuations are in the segment.

## Inputs
* `L` – the loop
* `H` – number of steps
* `R` – state set
* `i` – advisory at the start
* `x` – run, states with advisories

## Hypotheses
* `hx` – the run starts in `R` at the advisory `i`
* `hstep` – each of its steps is one of the loop

## Conclusion
* one set per step, and after each step the run is in its set at its advisory
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The image of a point is in a set that tracks the function. -/
private theorem aux_tracks_mem {m : ℕ} {X : PolyZonotope (Vec 𝕋 n)} {Y : PolyZonotope (Vec 𝕋 m)}
    {f : Vec ℝ n → Vec ℝ m} (h : X.Tracks Y f) {x : Vec ℝ n} (hx : x ∈ X.toSet) :
    f x ∈ Y.toSet := by
  obtain ⟨_, _, H⟩ := h
  obtain ⟨a, β, ha, hβ⟩ := PolyZonotope.mem_toSet_iff_containsAt.mp hx
  obtain ⟨a', γ, ha', -, -, hy⟩ := H a β x ha hβ
  exact PolyZonotope.mem_toSet_iff_containsAt.mpr ⟨a', γ, ha', hy⟩

/-- The box of a set holds each coordinate of its points. -/
private theorem aux_box_mem {m : ℕ} {R : PolyZonotope (Vec 𝕋 m)} {x : Vec ℝ m} (hx : x ∈ R.toSet)
    (k : Fin m) : toReal (R.zonotopeFold.interval.inf k) ≤ x k ∧
      x k ≤ toReal (R.zonotopeFold.interval.sup k) :=
  have h := Zonotope.interval_contains _ (PolyZonotope.zonotopeFold_contains R hx)
  h k

/-- An advisory with a largest score is the one that wins on the set. -/
private theorem SwitchedNetLoop.aux_winner_eq {Y : Interval (Vec 𝕋 K)} {j j' : Fin K}
    (hj : j ∈ SwitchedNetLoop.step_winner Y) {y : Vec ℝ K}
    (hy : ∀ k, toReal (Y.inf k) ≤ y k ∧ y k ≤ toReal (Y.sup k))
    (hmax : ∀ i, y i ≤ y j') : -- --- CONCL ---
    j' = j := by -- --- PROOF ---
  by_contra hne
  have h := List.find?_some hj
  have h' := List.all_eq_true.mp h j' (List.mem_finRange j')
  -- the lowest score of `j` is above the highest one of `j'`
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h'
  exact absurd (((hy j).1.trans (hmax j)).trans (hy j').2) (toReal_lt_of_ltStrict h').not_ge

/-- The generator-free zonotope holds its center. -/
private theorem aux_pt_mem {m : ℕ} (v : Vec 𝕋 m) : -- --- CONCL ---
    toRealVec v ∈ (⟨0, v, fun k => k.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩ :
      Zonotope (Vec 𝕋 m)).toSet := by -- --- PROOF ---
  refine ⟨toRealVec v, Zonotope.mem_nominalSet_iff.mpr ⟨fun k => k.elim0, fun k => k.elim0,
    fun k => ?_⟩, 0, fun _ => ⟨?_, ?_⟩, by simp⟩
  · simp [toRealVec]
  · exact toReal_zero.le
  · exact toReal_zero.ge

/-- The actuation of the step is in the set on the line. -/
private theorem SwitchedNetLoop.aux_actuation_mem (L : SwitchedNetLoop 𝕋 n K) (i j : Fin K)
    {lo hi : 𝕋} {v : ℝ} (hlo : toReal lo ≤ v) (hhi : v ≤ toReal hi) : -- --- CONCL ---
    (fun _ => L.actuation i j v) ∈ (L.step_actuation i j lo hi).toSet := by -- --- PROOF ---
  unfold SwitchedNetLoop.step_actuation
  dsimp only
  split_ifs with h₁ h₂
  · -- the whole box complies
    have hc : L.Complies j v := by
      obtain ⟨I, hI, h⟩ := (Option.any_eq_true _ _).mp h₁.2
      simp only [Bool.and_eq_true, Option.all_eq_true] at h
      exact ⟨I, hI, fun a ha => (toReal_le_of_le (h.1 a ha)).trans hlo,
        fun b hb => hhi.trans (toReal_le_of_le (h.2 b hb))⟩
    rw [SwitchedNetLoop.actuation, if_pos ⟨h₁.1, hc⟩]
    have h0 : (fun _ : Fin 1 => (0 : ℝ)) = toRealVec fun _ : Fin 1 => (zero : 𝕋) :=
      funext fun _ => toReal_zero.symm
    exact h0 ▸ aux_pt_mem _
  · -- either actuation is an end of the segment
    have key : ∀ t : ℝ, |t| ≤ 1 → (fun _ : Fin 1 => toReal (L.act j) / 2 +
        |toReal (L.act j)| / 2 * t) ∈ (⟨1, fun _ => half (L.act j),
          fun _ _ => half (absolute (L.act j)), ⟨fun _ => zero, fun _ => zero⟩⟩ :
            Zonotope (Vec 𝕋 1)).toSet := fun t ht =>
      ⟨_, Zonotope.mem_nominalSet_iff.mpr ⟨fun _ => t, fun _ => ht, fun _ => rfl⟩, 0,
        fun _ => ⟨toReal_zero.le, toReal_zero.ge⟩, by
          funext _; simp [toReal_half, toReal_absolute]⟩
    unfold SwitchedNetLoop.actuation
    rcases le_total 0 (toReal (L.act j)) with h0 | h0 <;> split_ifs
    · convert key (-1) (by norm_num) using 2; rw [abs_of_nonneg h0]; ring
    · convert key 1 (by norm_num) using 2; rw [abs_of_nonneg h0]; ring
    · convert key 1 (by norm_num) using 2; rw [abs_of_nonpos h0]; ring
    · convert key (-1) (by norm_num) using 2; rw [abs_of_nonpos h0]; ring
  · -- the advisory changes, or nothing in the box complies
    rw [SwitchedNetLoop.actuation, if_neg]
    · exact aux_pt_mem fun _ : Fin 1 => L.act j
    · rintro ⟨hij, I, hI, h⟩
      refine h₂ ⟨hij, (Option.any_eq_true _ _).mpr ⟨I, hI, ?_⟩⟩
      simp only [Bool.and_eq_true, Option.all_eq_true, Bool.not_eq_true']
      -- a bound certified to miss the box would miss the point
      exact ⟨fun a ha => Bool.eq_false_iff.mpr fun hs =>
          ((h.1 a ha).trans hhi).not_gt (toReal_lt_of_ltStrict hs),
        fun b hb => Bool.eq_false_iff.mpr fun hs =>
          (hlo.trans (h.2 b hb)).not_gt (toReal_lt_of_ltStrict hs)⟩

/-- The state after a step is in the set of the step. -/
private theorem SwitchedNetLoop.aux_plant_mem (L : SwitchedNetLoop 𝕋 n K)
    {R : PolyZonotope (Vec 𝕋 n)} (i j : Fin K) {x : Vec ℝ n} (hx : x ∈ R.toSet) : -- --- CONCL ---
    toRealMat L.A *ᵥ x + (L.actuation i j (x L.watch) • toRealVec L.d + toRealVec L.b) ∈
      (L.step_plant R i j).toSet := by -- --- PROOF ---
  unfold SwitchedNetLoop.step_plant
  dsimp only
  rw [PolyZonotope.materialise_eq]
  have hbox := aux_box_mem hx L.watch
  -- the plant's image, and the actuation through `d` with the drift
  refine PolyZonotope.plus_outer _ _ (Set.add_mem_add (PolyZonotope.mtimes_outer _ _ ⟨x, hx, rfl⟩)
    (Zonotope.ofIndep_outer _ (Zonotope.plus_outer _ _ (Set.add_mem_add ?_ (aux_pt_mem _)))))
  refine Zonotope.mtimes_outer _ _ ⟨_, L.aux_actuation_mem i j hbox.1 hbox.2, ?_⟩
  funext k
  simp [Matrix.mulVec, dotProduct, toRealMat, toRealVec, mul_comm]


-- =======================================  MAIN THEOREM  ======================================= --

theorem SwitchedNetLoop.reachPolyFloat_outer (L : SwitchedNetLoop 𝕋 n K) (H : ℕ)
    (R : PolyZonotope (Vec 𝕋 n)) (i : Fin K) (x : ℕ → Vec ℝ n × Fin K)
    (hx : (x 0).1 ∈ R.toSet ∧ (x 0).2 = i)
    (hstep : ∀ k < H, L.IsStep (x k) (x (k + 1))) : -- --- CONCL ---
    ∀ Rs ∈ L.reachPolyFloat H R i, Rs.length = H ∧
      ∀ (k : ℕ) (hk : k < Rs.length), (x (k + 1)).1 ∈ Rs[k].1.toSet ∧
        (x (k + 1)).2 = Rs[k].2 := by -- --- PROOF ---
  induction H generalizing R i x with
  | zero =>
    rintro Rs ⟨⟩
    exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | succ H ih =>
    intro Rs hRs
    simp only [SwitchedNetLoop.reachPolyFloat, Option.mem_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hRs
    obtain ⟨j, hj, rest, hrest, rfl⟩ := hRs
    obtain ⟨hR, rfl⟩ := hx
    obtain ⟨hmax, hnext⟩ := hstep 0 (Nat.succ_pos H)
    -- the scores are in their box, so the run takes the advisory that wins
    have hj' : (x 1).2 = j := SwitchedNetLoop.aux_winner_eq hj
      (aux_box_mem (aux_tracks_mem ((L.net (x 0).2).enclosePoly_tracks R) hR)) hmax
    have hR' : (x 1).1 ∈ (L.step_plant R (x 0).2 j).toSet := by
      rw [show (x 1).1 = _ from hnext, hj']
      exact L.aux_plant_mem _ _ hR
    -- the steps after it
    obtain ⟨hl, h⟩ := ih _ j (fun k => x (k + 1)) ⟨hR', hj'⟩
      (fun k hk => hstep (k + 1) (Nat.succ_lt_succ hk)) rest hrest
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨hR', hj'⟩
    | succ k => exact h k (by simpa using hk)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
