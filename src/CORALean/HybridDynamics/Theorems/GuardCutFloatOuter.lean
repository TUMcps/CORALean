module

public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectHPolytopeOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.RescaleIterFloatOuter
public import CORALean.ContSet.Conversion.Float.Theorems.ZonoBundleConZonotopeAllContains
public import CORALean.ContSet.HPolytope.Float.Theorems.ErrFreeOfIsErrFree
public import CORALean.ContSet.HPolytope.Float.Theorems.MemToSet
public import CORALean.ContSet.Interval.Float.Theorems.OrListOuter
public import CORALean.ContSet.Interval.Float.Theorems.RepresentsaEmptySetSound
public import CORALean.ContSet.ZonoBundle.Float.Theorems.BoxMeetMem
public import CORALean.ContSet.ZonoBundle.Float.Theorems.OfListExact
public import CORALean.HybridDynamics.Operations.GuardCutFloat
public import CORALean.HybridDynamics.Theorems.GuardIntersectNondetHFloatOuter
public import CORALean.HybridDynamics.Theorems.ZonoGirardBoxFloatMem

@[expose] public section

/-!
# `Location.guardCutFloat` holds the part of the sets in the guard

A state in one of the bundles and in the guard is in every member: its coordinates `Bᵀ x` are in the
box of every member of its bundle, so in the box of the set, which is not empty and so not left out
of the join; and `x = B (Bᵀ x) + (I - B Bᵀ) x`, whatever the basis is. So the answer is a bundle,
never the certainly empty cut.

## Inputs
* `method` – guard intersection
* `Bs` – bases of the crossing
* `R₀` – first set of the crossing
* `Rs` – other sets of the crossing
* `guard` – guard of the transition
* `R` – set of the state
* `x` – state in the guard

## Hypotheses
* `hR` – `R` is one of the sets
* `hx` – the state lies in it
* `hg` – the state lies in the guard

## Conclusion
* the answer is a bundle that holds the state
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic Matrix ContSet
  ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A box with a point in it is not certainly empty. -/
private theorem aux_nonempty {I : Interval (Vec 𝕋 n)} {y : Vec ℝ n} (hy : y ∈ I.toSet) :
    I.representsa_emptySet = false := by
  by_contra h
  rw [Interval.representsa_emptySet_sound (by simpa using h)] at hy
  exact hy

omit [ToRat 𝕋] in
/-- Swapping crossed ends keeps the box of a point, whose ends do not cross. -/
private theorem aux_close {I : Interval (Vec 𝕋 n)} {y : Vec ℝ n}
    (hy : y ∈ I.toSet) : -- --- CONCL ---
    y ∈ (Location.step_cutClose I).toSet := by -- --- PROOF ---
  unfold Location.step_cutClose
  rw [Interval.materialise_eq]
  refine Interval.mem_vec_iff.mpr fun i => ?_
  have h := Interval.mem_vec_iff.mp hy i
  have hn : FloatOps.ltStrict (I.sup i) (I.inf i) = false := by
    by_contra hc
    exact absurd (toReal_lt_of_ltStrict (by simpa using hc)) (not_lt.mpr (h.1.trans h.2))
  simpa [hn] using h

omit [ToRat 𝕋] in
/-- A point of one of the boxes is in the join, which exists. -/
private theorem aux_join {Is : List (Interval (Vec 𝕋 n))} {I : Interval (Vec 𝕋 n)} (hI : I ∈ Is)
    {y : Vec ℝ n} (hy : y ∈ I.toSet) : -- --- CONCL ---
    ∃ J, Location.step_cutJoin Is = some J ∧ y ∈ J.toSet := by -- --- PROOF ---
  have hy' := aux_close hy
  have hmem : Location.step_cutClose I ∈
      (Is.map Location.step_cutClose).filter fun I => !I.representsa_emptySet :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem hI, by simp [aux_nonempty hy']⟩
  unfold Location.step_cutJoin
  split
  · rename_i h; rw [h] at hmem; simp at hmem
  · rename_i J Js h
    rw [h] at hmem
    exact ⟨_, rfl, Interval.mem_orList hmem hy'⟩

omit [ToRat 𝕋] in
/-- A state with its coordinates in the box is in the member of the basis. -/
private theorem aux_member (B : Mat 𝕋 n n) {X box : Interval (Vec 𝕋 n)} {x : Vec ℝ n}
    (hX : x ∈ X.toSet) (hx : Scalar.toRealMat Bᵀ *ᵥ x ∈ box.toSet) : -- --- CONCL ---
    x ∈ (Location.step_cutMember B X box).toSet := by -- --- PROOF ---
  unfold Location.step_cutMember
  rw [Zonotope.materialise_eq]
  exact Location.orthDefectFloat_mem B _ _ hX
    (Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B box.zonotope
      (Set.mem_biUnion rfl (Set.mem_image_of_mem (fun v => Scalar.toRealMat B *ᵥ v)
        (Interval.zonotope_contains _ hx))))

/-- The coordinates of a state in the guard are in the box of a set cut by it. -/
private theorem aux_box (m : ConZonotope.BoxMethod) (B : Mat 𝕋 n n)
    {guard : HPolytope 𝕋 (Vec 𝕋 n)} {cZ : ConZonotope 𝕋 (Vec 𝕋 n)} {x : Vec ℝ n}
    (hx : x ∈ cZ.toSet) (hg : x ∈ guard.toSet) : -- --- CONCL ---
    Scalar.toRealMat Bᵀ *ᵥ x ∈ (Location.step_cutBox m B guard cZ).toSet := by -- --- PROOF ---
  unfold Location.step_cutBox Location.step_cutSet
  rw [Interval.materialise_eq]
  have h := ConZonotope.intersectHPolytope_outer _ guard hx hg
  generalize cZ.intersectHPolytope guard = cZ' at h ⊢
  exact ConZonotope.box_contains m _
    (Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := fun k => ConZonotope 𝕋 (Vec 𝕋 k)) Bᵀ cZ'
      (Set.mem_biUnion rfl (Set.mem_image_of_mem _ h)))

/-- The member of a basis exists and holds the state. -/
private theorem aux_basis (method : GuardMethod) {guard : HPolytope 𝕋 (Vec 𝕋 n)} {nv : Vec 𝕋 n}
    {γ : 𝕋} {X : Interval (Vec 𝕋 n)} {Rs : List (ZonoBundle (Vec 𝕋 n))} (B : Mat 𝕋 n n)
    {R : ZonoBundle (Vec 𝕋 n)} (hR : R ∈ Rs) (hk : 0 < R.k) {x : Vec ℝ n} (hx : x ∈ R.toSet)
    (hX : x ∈ X.toSet) (hg : x ∈ guard.toSet)
    (hγ : method = .zonoGirard → x ⬝ᵥ toRealVec nv = toReal γ) : -- --- CONCL ---
    ∃ Z, Location.step_cutBasis method guard nv γ X Rs B = some Z ∧
      x ∈ Z.toSet := by -- --- PROOF ---
  have hZ : ∀ i, x ∈ (R.Z i).toSet := fun i => SetIntersection.mem_toSet_ofFn.mp hx i
  unfold Location.step_cutBasis Location.step_cutBasisBox
  cases method with
  | zonoGirard =>
    obtain ⟨box, hbox, hb⟩ := aux_join (List.mem_map_of_mem (f := ZonoBundle.boxMeet fun Z =>
      Location.zonoGirardBoxFloat B Z [] nv γ) hR) (ZonoBundle.mem_boxMeet _ hk fun i =>
        Location.zonoGirardBoxFloat_mem B (R.Z i) [] nv γ List.mem_cons_self (hZ i) (hγ rfl))
    have hm := aux_member B hX hb
    dsimp only
    simp only [hbox]
    split_ifs
    · exact ⟨_, rfl, hm⟩
    · -- the cut by all rows, its factors bounded, then without its constraints
      obtain ⟨cZ, hcZ, hx'⟩ := ConZonotope.rescaleIterFloat_outer _ (half^[52] FloatOps.one)
        (ConZonotope.intersectHPolytope_outer _ guard (Zonotope.conZonotope_contains _ hm) hg)
      unfold Location.step_cutTighten
      rw [hcZ]
      exact ⟨_, rfl, ConZonotope.zonotope_contains _ hx'⟩
  | nondet m =>
    -- the box of the sets, then the box of the cut
    obtain ⟨box, hbox, hb⟩ := aux_join (List.mem_map_of_mem (f := ZonoBundle.boxMeet fun Z =>
      (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) Bᵀ Z).interval) hR)
      (ZonoBundle.mem_boxMeet _ hk fun i =>
        Zonotope.interval_contains _ (Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) Bᵀ (R.Z i)
          (Set.mem_biUnion rfl (Set.mem_image_of_mem _ (hZ i)))))
    have hc := aux_close (aux_box m B (Zonotope.conZonotope_contains _ (aux_member B hX hb)) hg)
    dsimp only
    simp only [hbox]
    rw [if_neg (by simp [aux_nonempty hc])]
    exact ⟨_, rfl, aux_member B hX hc⟩
  | conZonotope order m =>
    -- each set reduced, cut and boxed
    have hred : x ∈ ((R.reduce order).materialise).toSet := by
      rw [ZonoBundle.materialise_eq]
      exact ZonoBundle.reduce_outer R order hx
    have hc := aux_box m B (guard := guard)
      (ZonoBundle.conZonotopeAll_contains (R.reduce order).materialise hk hred) hg
    obtain ⟨box, hbox, hb⟩ := aux_join (List.mem_map_of_mem (f := fun R : ZonoBundle (Vec 𝕋 n) =>
      if hk : 0 < R.k then
        Location.step_cutBox m B guard ((R.reduce order).materialise.conZonotopeAll hk)
      else Interval.origin n) hR) (y := Scalar.toRealMat Bᵀ *ᵥ x) (by rw [dif_pos hk]; exact hc)
    exact ⟨_, by dsimp only; simp only [hbox], aux_member B hX hb⟩

/-- A `mapM` in `Option` whose entries all have an answer with `P` has a list of such answers. -/
private theorem aux_mapM {α β : Type} {f : α → Option β} {P : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b ∧ P b) → ∃ l', l.mapM f = some l' ∧ ∀ b ∈ l', P b
  | [], _ => ⟨[], by simp, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb, hPb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl', hP⟩ := aux_mapM fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: l', by simp [List.mapM_cons, hb, hl'], fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hPb
    · exact hP b' hb'

omit [ToRat 𝕋] in
/-- A point of the polytope lies on the hyperplane of its first equality row. -/
private theorem aux_firstEquality {P : HPolytope 𝕋 (Vec 𝕋 n)} {x : Vec ℝ n}
    (hx : x ∈ P.toSet) : -- --- CONCL ---
    ∀ ad ∈ P.firstEquality?, x ⬝ᵥ toRealVec ad.1 = toReal ad.2 := by -- --- PROOF ---
  intro ad h
  unfold HPolytope.firstEquality? at h
  split_ifs at h with hP
  · cases Option.mem_some_iff.mp h
    have := ((HPolytope.mem_toSet_iff (HPolytope.errFree_of_isErrFree hP.1)).mp hx).2 ⟨0, hP.2⟩
    rw [Matrix.mulVec, dotProduct_comm] at this
    exact this
  · exact absurd h (by simp)


-- =======================================  MAIN THEOREM  ======================================= --

/-- A state in one of the sets and in the guard lies in the answer, which is a bundle. -/
theorem Location.guardCutFloat_outer (method : GuardMethod) (Bs : List (Mat 𝕋 n n))
    (R₀ : ZonoBundle (Vec 𝕋 n)) (Rs : List (ZonoBundle (Vec 𝕋 n)))
    (guard : HPolytope 𝕋 (Vec 𝕋 n)) {R : ZonoBundle (Vec 𝕋 n)} (hR : R ∈ R₀ :: Rs) {x : Vec ℝ n}
    (hx : x ∈ R.toSet) (hg : x ∈ guard.toSet) : -- --- CONCL ---
    ∀ r ∈ Location.guardCutFloat method Bs R₀ Rs guard,
      ∃ zB, r = some zB ∧ x ∈ zB.toSet := by -- --- PROOF ---
  intro r h
  rw [Option.mem_def, Location.guardCutFloat] at h
  split_ifs at h with hno
  simp only [Bool.or_eq_true, not_or] at hno
  obtain ⟨hany, href⟩ := hno
  have hk : ∀ R' ∈ R₀ :: Rs, 0 < R'.k := by
    intro R' hR'
    by_contra h0
    exact hany (List.any_eq_true.mpr ⟨R', hR', by simpa using h0⟩)
  -- the box of all sets
  set X := Location.step_cutHull R₀ Rs with hXdef
  have hX : x ∈ X.toSet := by
    rw [hXdef, Location.step_cutHull]
    refine Interval.mem_orList (I := R.boxMeet Zonotope.interval) ?_
      (ZonoBundle.mem_boxMeet _ (hk R hR) fun i =>
        Zonotope.interval_contains _ (SetIntersection.mem_toSet_ofFn.mp hx i))
    rw [← List.map_cons (f := ZonoBundle.boxMeet Zonotope.interval)]
    exact List.mem_map_of_mem hR
  -- the hyperplane, where the method needs one
  have main : ∀ nv γ, (method = .zonoGirard → x ⬝ᵥ toRealVec nv = toReal γ) →
      ∃ zB, (Bs.mapM (Location.step_cutBasis method guard nv γ X (R₀ :: Rs))).map
        ZonoBundle.ofList = some zB ∧ x ∈ zB.toSet := by
    intro nv γ hγ
    obtain ⟨l, hl, hP⟩ := aux_mapM (l := Bs)
      (f := Location.step_cutBasis method guard nv γ X (R₀ :: Rs))
      (P := fun Z : Zonotope (Vec 𝕋 n) => x ∈ Z.toSet) fun B _ =>
      aux_basis method B hR (hk R hR) hx hX hg hγ
    exact ⟨_, by rw [hl]; rfl, (ZonoBundle.mem_ofList_iff l).mpr hP⟩
  simp only [Option.some.injEq] at h
  subst h
  refine main _ _ fun hm => ?_
  subst hm
  obtain ⟨ad, had⟩ := Option.isSome_iff_exists.mp
    (Option.isSome_iff_ne_none.mpr (by simpa [Location.step_cutRefused] using href))
  rw [had, Option.getD_some]
  exact aux_firstEquality hg ad had

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
