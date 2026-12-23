module

public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopePolyZonotopeContains
public import CORALean.ContSet.Interval.Float.Theorems.OrListOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.Basic
public import CORALean.ContSet.ZonoBundle.Float.Theorems.OfListExact
public import CORALean.HybridDynamics.Operations.GuardRegionCutFloat
public import CORALean.HybridDynamics.Theorems.GuardCutFloatOuter
public import CORALean.HybridDynamics.Theorems.LevelSetIntersectSoundFloatOuter
public import CORALean.HybridDynamics.Theorems.LevelSetTightenDomainFloatOuter

@[expose] public section

/-!
# `GuardRegion.cutFloat` keeps every state of the crossing in the guard

A state of one of the sets is in its zonotope. For a polytope `Location.guardCutFloat_outer` puts it
in the bundle, hence in each member. For a level set it is in the joined box and solves the
equalities, so the contraction keeps it (`tightenDomainFloat_outer`), and so does the expansion of
the first equality (`intersectSoundFloat_outer`).

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `roots` – bisections of a root
* `tol` – tolerance of a point on the level set
* `order` – order of equal exponent columns
* `method` – intersection with a polytope
* `basis` – bases of a crossing of a polytope
* `G` – guard
* `R₀` – first set of the crossing
* `Rs` – other sets of the crossing
* `R` – set of the state
* `x` – state

## Hypotheses
* `hR` – the set is one of the crossing
* `hx` – the state is in it
* `hG` – the state is in the guard

## Conclusion
* a cut is returned that holds the state, unless the polytope is not cut
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic

variable {n : ℕ} {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A box lies in the polynomial zonotope of it. -/
private theorem aux_set {I : Interval (Vec 𝕋 n)} {x : Vec ℝ n} (hx : x ∈ I.toSet) :
    x ∈ I.zonotope.polyZonotope.materialise.toSet := by
  rw [PolyZonotope.materialise_eq]
  exact Zonotope.polyZonotope_contains _ (Interval.zonotope_contains _ hx)

/-- The cut by a level set keeps the states of the box on it. -/
private theorem aux_cutLevel (p k roots : ℕ) (tol : 𝕋) (order : ℕ → Array (Array ℕ) → Array ℕ)
    {cs : List (DynExpr 𝕋 × Bool)} {B : Interval (Vec 𝕋 n)} {x : Vec ℝ n} (hx : x ∈ B.toSet)
    (hG : x ∈ (GuardRegion.level cs : GuardRegion 𝕋 n).toSet) : -- --- CONCL ---
    ∃ S, GuardRegion.step_cutLevel p k roots tol order cs B = some S ∧
      x ∈ S.toSet := by -- --- PROOF ---
  -- the equalities hold at the state
  have heqs : ∀ f ∈ (cs.filter Prod.snd).map Prod.fst, f.eval x (Fin.elim0 : Vec ℝ 0) = 0 := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hc, h2⟩ := List.mem_filter.mp hc
    have := hG c hc
    rwa [if_pos h2] at this
  obtain ⟨B', hB', hxB'⟩ := Float.LevelSet.tightenDomainFloat_outer p k roots _ B hx heqs
  unfold GuardRegion.step_cutLevel
  dsimp only
  rw [hB']
  dsimp only
  split
  · exact ⟨_, rfl, aux_set hxB'⟩
  · -- the expansion of the first equality
    rename_i f fs hfs
    obtain ⟨R, hR, hxR⟩ := Float.LevelSet.intersectSoundFloat_outer p k roots f tol order _
      (aux_set hxB') (heqs f (by rw [hfs]; exact List.mem_cons_self))
    rw [hR]
    cases R with
    | inl I => exact ⟨_, rfl, aux_set hxR⟩
    | inr S => exact ⟨_, rfl, by rw [PolyZonotope.materialise_eq]; exact hxR⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- A state of one of the sets that is in the guard is in the cut. -/
theorem GuardRegion.cutFloat_outer {p k roots : ℕ} {tol : 𝕋}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {method : GuardMethod}
    {basis : Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n)}
    {G : GuardRegion 𝕋 n} {R₀ : PolyZonotope (Vec 𝕋 n)} {Rs : List (PolyZonotope (Vec 𝕋 n))}
    {R : PolyZonotope (Vec 𝕋 n)} {x : Vec ℝ n} (hR : R ∈ R₀ :: Rs) (hx : x ∈ R.toSet)
    (hG : x ∈ G.toSet) : -- --- CONCL ---
    ∀ r ∈ G.cutFloat p k roots tol order method basis R₀ Rs,
      ∃ S, r = some S ∧ x ∈ S.toSet := by -- --- PROOF ---
  intro r hr
  have hZ : x ∈ R.zonotopeFold.toSet := PolyZonotope.zonotopeFold_contains R hx
  rw [Option.mem_def] at hr
  cases G with
  | polytope P =>
    simp only [GuardRegion.cutFloat, GuardRegion.step_cutPolytope] at hr
    -- the set as a bundle, cut by the polytope
    have hb : x ∈ (ZonoBundle.ofList [R.zonotopeFold.materialise]).toSet :=
      (ZonoBundle.mem_ofList_iff _).mpr fun Z hZ' => by
        rw [List.mem_singleton.mp hZ', Zonotope.materialise_eq]; exact hZ
    have hmem : ZonoBundle.ofList [R.zonotopeFold.materialise] ∈ (R₀ :: Rs).map
        fun S => ZonoBundle.ofList [S.zonotopeFold.materialise] := List.mem_map_of_mem hR
    split at hr
    · simp at hr
    · rename_i hcut
      obtain ⟨zB, hzB, -⟩ := Location.guardCutFloat_outer _ _ _ _ P
        (R := ZonoBundle.ofList [R.zonotopeFold.materialise])
        hmem hb hG _ hcut
      simp at hzB
    · rename_i zB hcut
      obtain ⟨zB', hzB, hxB⟩ := Location.guardCutFloat_outer _ _ _ _ P
        (R := ZonoBundle.ofList [R.zonotopeFold.materialise])
        hmem hb hG _ hcut
      cases hzB
      split_ifs at hr with hk
      cases hr
      -- the first member of the cut bundle
      refine ⟨_, rfl, ?_⟩
      rw [PolyZonotope.materialise_eq]
      exact Zonotope.polyZonotope_contains _ (SetIntersection.mem_toSet_ofFn.mp hxB ⟨0, hk⟩)
  | level cs =>
    simp only [GuardRegion.cutFloat, Option.some.injEq] at hr
    subst hr
    -- the state is in the joined box
    refine aux_cutLevel p k roots tol order ?_ hG
    simp only [Interval.materialise_eq, Zonotope.materialise_eq]
    exact Interval.mem_orList (I := R.zonotopeFold.interval) (by
      rw [← List.map_cons (f := fun S : PolyZonotope (Vec 𝕋 n) => S.zonotopeFold.interval)]
      exact List.mem_map_of_mem hR) (Zonotope.interval_contains _ hZ)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
