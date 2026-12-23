module

public import CORALean.ContSet.Zonotope.Float.Theorems.AllPiecesSound
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSame
public import CORALean.ContDynamics.NonlinearSys.Theorems.FlowUpFloatSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.IsFlowNotInward
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.HPolytope.Float.Theorems.RowsOfMemToSet
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.HybridDynamics.Operations.GuardRegionInwardFloat
public import CORALean.HybridDynamics.Theorems.LevelSetTightenDomainFloatOuter

@[expose] public section

/-!
# No stay of positive length leaves a set through a guard its flow points away from

If `GuardRegion.inwardFloat` drops a set, no flow that stays in the invariant for a positive time
ends in the set and on the guard. The function that orients the guard is at most zero on the
invariant and at least zero on the guard, and so zero at such an end, which the contracted box
therefore holds; its growth there is below zero for every input, and `IsFlow.not_inward` rules the
flow out. A stay of length zero is not covered: a run may enter the location on the guard and leave
at once, and the set it enters in is no less on the guard for its flow.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `roots` – bisections of a root
* `split` – largest number of halvings of the zonotope
* `inv` – invariant
* `G` – guard
* `f` – trees of the flow
* `U` – input set
* `S` – reach set
* `sys` – the system of the flow
* `τ` – length of the stay
* `x` – the stay

## Hypotheses
* `hsys` – the field is the trees' value
* `hx` – the stay is a flow of the system
* `hτ` – it has a positive length
* `hinv` – it stays in the invariant
* `hS` – its end is in the set
* `hG` – its end is on the guard

## Conclusion
* the set is kept
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic ContSetLike Matrix

variable {n m : ℕ} {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- Trees of the same shape have the same value. -/
private theorem aux_eval_eq_of_same {a b : DynExpr 𝕋} (h : a.same b = true) (x : Vec ℝ n)
    (u : Vec ℝ m) : -- --- CONCL ---
    a.eval x u = b.eval x u := by -- --- PROOF ---
  induction a generalizing b with
  | zero | one => cases b <;> simp_all [DynExpr.same]
  | const c =>
    cases b <;> simp only [DynExpr.same, Bool.and_eq_true, Bool.false_eq_true] at h
    exact le_antisymm (toReal_le_of_le h.1) (toReal_le_of_le h.2)
  | x i | u i => cases b <;> simp_all [DynExpr.same]
  | add a c iha ihc | sub a c iha ihc | mul a c iha ihc | div a c iha ihc =>
    cases b <;> simp only [DynExpr.same, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [DynExpr.eval, iha h.1, ihc h.2]
  | neg a iha | sin a iha | cos a iha | exp a iha | sqrt a iha | log a iha | tan a iha
  | atan a iha =>
    cases b <;> simp only [DynExpr.same, Bool.false_eq_true] at h
    simp only [DynExpr.eval, iha h]
  | pow a k iha =>
    cases b <;> simp only [DynExpr.same, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    simp only [DynExpr.eval, iha h.1, h.2]

omit [ToRat 𝕋] in
/-- Every halfspace of a polytope's rows holds it. -/
private theorem aux_halfspaces {P : HPolytope 𝕋 (Vec 𝕋 n)} {r : Vec 𝕋 n × 𝕋}
    (hr : r ∈ GuardRegion.step_halfspaces P) {x : Vec ℝ n} (hx : x ∈ P.toSet) : -- --- CONCL ---
    ∑ j, toReal (r.1 j) * x j ≤ toReal r.2 := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := HPolytope.rows_of_mem_toSet hx
  simp only [GuardRegion.step_halfspaces, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and] at hr
  rcases hr with ⟨i, rfl⟩ | ⟨i, rfl | rfl⟩
  · exact h1 i
  · exact (h2 i).1
  · refine le_trans (le_of_eq ?_) (h2 i).2
    simp only [Pi.neg_apply, toReal_neg', neg_mul, Finset.sum_neg_distrib]
    rfl

omit [ToRat 𝕋] in
/-- The value of a row's tree. -/
private theorem aux_rowTree (c : Vec 𝕋 n) (d : 𝕋) (x : Vec ℝ n) (u : Vec ℝ 0) : -- --- CONCL ---
    (GuardRegion.step_rowTree c d).eval x u
      = ∑ j, toReal (c j) * x j - toReal d := by -- --- PROOF ---
  have key : ∀ (l : List (Fin n)) (t : DynExpr 𝕋),
      (l.foldl (fun t j => if HPolytope.eqScalar (c j) zero then t
        else .add t (.mul (.const (c j)) (.x j))) t).eval x u
        = t.eval x u + (l.map fun j => toReal (c j) * x j).sum := by
    intro l
    induction l with
    | nil => intro t; simp
    | cons j l ih =>
      intro t
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      split
      · rename_i h
        rw [HPolytope.toReal_eq_of_eqScalar h, toReal_zero, zero_mul, add_zero]
      · simp [DynExpr.eval]
  rw [GuardRegion.step_rowTree, DynExpr.eval, key, ← List.ofFn_eq_map, List.sum_ofFn]
  simp [DynExpr.eval]

omit [ToRat 𝕋] in
/-- A constraint's functions are at most zero where it holds. -/
private theorem aux_signed {cs : List (DynExpr 𝕋 × Bool)} {h : DynExpr 𝕋}
    (hh : h ∈ cs.flatMap GuardRegion.step_signed) {x : Vec ℝ n}
    (hx : x ∈ (GuardRegion.level cs).toSet) : -- --- CONCL ---
    h.eval x (Fin.elim0 : Vec ℝ 0) ≤ 0 := by -- --- PROOF ---
  obtain ⟨c, hc, hhc⟩ := List.mem_flatMap.mp hh
  have hcx := hx c hc
  unfold GuardRegion.step_signed at hhc
  split at hhc
  · rename_i heq
    rw [if_pos heq] at hcx
    rcases List.mem_cons.mp hhc with rfl | hhc
    · exact hcx.le
    · rw [List.mem_singleton.mp hhc]
      simp [DynExpr.eval, hcx]
  · rename_i heq
    rw [if_neg heq] at hcx
    rw [List.mem_singleton.mp hhc]
    exact hcx

omit [ToRat 𝕋] in
/-- A function that orients the guard is at most zero on the invariant, at least on the guard. -/
private theorem aux_outward {inv G : GuardRegion 𝕋 n} {h : DynExpr 𝕋}
    (hh : h ∈ GuardRegion.step_outward inv G) : -- --- CONCL ---
    (∀ x ∈ inv.toSet, h.eval x (Fin.elim0 : Vec ℝ 0) ≤ 0) ∧
      ∀ x ∈ G.toSet, 0 ≤ h.eval x (Fin.elim0 : Vec ℝ 0) := by -- --- PROOF ---
  cases inv with
  | polytope P =>
    cases G with
    | level ds => simp [GuardRegion.step_outward] at hh
    | polytope Q =>
      -- a row of the invariant that is the opposite of one of the guard's
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh
      obtain ⟨hr, hany⟩ := List.mem_filter.mp hr
      obtain ⟨s, hs, hsr⟩ := List.any_eq_true.mp hany
      rw [Bool.and_eq_true] at hsr
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [aux_rowTree]
        exact sub_nonpos.2 (aux_halfspaces hr hx)
      · rw [aux_rowTree]
        have h1 := aux_halfspaces hs hx
        have h2 := toReal_le_of_le hsr.2
        have h3 : ∑ j, toReal (s.1 j) * x j = -∑ j, toReal (r.1 j) * x j := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            rw [HPolytope.toReal_eq_of_eqVec hsr.1 j, Pi.neg_apply, toReal_neg', neg_mul]
        rw [toReal_neg'] at h2
        linarith
  | level cs =>
    cases G with
    | polytope Q => simp [GuardRegion.step_outward] at hh
    | level ds =>
      -- a constraint of the invariant that is one of the guard's
      obtain ⟨hh, hany⟩ := List.mem_filter.mp hh
      obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hany
      refine ⟨fun x hx => aux_signed hh hx, fun x hx => ?_⟩
      have h1 := aux_signed hg hx
      rcases (Bool.or_eq_true _ _).mp hgh with hs | hs
      · have h2 := aux_eval_eq_of_same hs x (Fin.elim0 : Vec ℝ 0)
        rw [DynExpr.eval] at h2
        linarith
      · have h2 := aux_eval_eq_of_same hs x (Fin.elim0 : Vec ℝ 0)
        rw [DynExpr.eval] at h2
        linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem GuardRegion.inwardFloat_sound {p k roots split : ℕ} {inv G : GuardRegion 𝕋 n}
    {f : Fin n → DynExpr 𝕋} {U : Zonotope (Vec 𝕋 m)} {S : PolyZonotope (Vec 𝕋 n)}
    {sys : NonlinearSys n m} (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u) {τ : ℝ}
    {x : ℝ → Vec ℝ n} (hx : sys.IsFlow U.toSet τ x) (hτ : 0 < τ)
    (hinv : ∀ t ∈ Set.Icc 0 τ, x t ∈ inv.toSet) (hS : x τ ∈ S.toSet)
    (hG : x τ ∈ G.toSet) : -- --- CONCL ---
    GuardRegion.inwardFloat p k roots split inv f U G S = false := by -- --- PROOF ---
  by_contra hc
  rw [Bool.not_eq_false, GuardRegion.inwardFloat] at hc
  -- a box that holds the end passed the test
  obtain ⟨B₀, hc, hB⟩ := Zonotope.exists_box_of_allPieces hc
    (by rw [Zonotope.materialise_eq]; exact PolyZonotope.zonotopeFold_contains S hS)
  obtain ⟨h, hh, hdrop⟩ := List.any_eq_true.mp hc
  obtain ⟨hle, hge⟩ := aux_outward hh
  have h0 := hge _ hG
  have heq := le_antisymm (hle _ (hinv τ ⟨hτ.le, le_rfl⟩)) h0
  -- the contracted box holds the end
  obtain ⟨B, hBe, hxB⟩ := Float.LevelSet.tightenDomainFloat_outer p k roots [h] _ hB
    fun g hg => by rw [List.mem_singleton.mp hg]; exact heq
  simp only [hBe] at hdrop
  split at hdrop
  · exact absurd hdrop (by simp)
  rename_i v hv
  have hneg := toReal_lt_of_ltStrict hdrop
  rw [toReal_zero] at hneg
  -- the growth is below zero for every input
  have key := fun u (hu : u ∈ U.toSet) =>
    NonlinearSys.flowUpFloat_sound hv hxB (Zonotope.interval_contains U hu)
  obtain ⟨u₀, hu₀⟩ : ∃ u, u ∈ U.toSet := by
    obtain ⟨u, y, traj⟩ := hx
    exact ⟨u 0, traj.input 0 ⟨le_rfl, hτ.le⟩⟩
  refine hx.not_inward (CompactSet.isCompact_toSet U) (e := h) hτ (fun t ht => hle _ (hinv t ht)) h0
    (key u₀ hu₀).1 (fun j => ((key u₀ hu₀).2.1 j).1) (fun u hu => ?_) fun u hu => ?_
  · simp only [hsys]
    exact continuousAt_pi.2 fun j => (((key u hu).2.1 j).2.contDiffAt (k := 1)).continuousAt
  · simp only [hsys]
    exact lt_of_le_of_lt (key u hu).2.2 hneg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
