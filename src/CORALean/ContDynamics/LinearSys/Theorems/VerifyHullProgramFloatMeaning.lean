module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyHullProgramFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyDotFloatReal
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoGeneratorsMem

@[expose] public section

/-!
# The hull program ranges over the points of the zonotope in a polytope

Over ℝ, where nothing is rounded, its values are `s (z_d - c_d)` over these points `z`, so the least
ones for `s = ±1` give the interval hull. In floats the program is the rounded one, and
`IndexedProgram.certify_encloses` bounds its value.

## Inputs
* `Z` – zonotope with a box
* `P` – halfspaces of a specification
* `d` – coordinate
* `s` – sign

## Hypotheses
* `hr` – the box has no negative width

## Conclusion
* `s c_d` plus the values of the program are the values `s z_d` over the intersection
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyHullProgramFloat_meaning (Z : LinearSys.VerifyZono ℝ q)
    (hr : ∀ i, 0 ≤ Z.r i) (P : LinearSys.VerifyPolytope ℝ q) (d : Fin q) (s : ℝ) : -- --- CONCL ---
    let L := LinearSys.verifyHullProgramFloat Z P d s
    (fun y => s * Z.c d + L.value y) '' L.Feasible =
      (fun z => s * z d) '' (Z.toSet ∩ P.toSet) := by -- --- PROOF ---
  intro L
  have hval : ∀ y, L.value y = s * ∑ j, Z.generators[j] d * y j := by
    intro y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  -- a row at the factors is the halfspace at the point
  have hrow : ∀ (ab : Vec ℝ q × ℝ) (y : Fin Z.generators.length → ℝ),
      ∑ j, LinearSys.verifyDotFloat ab.1 Z.generators[j] * y j ≤
        ab.2 - LinearSys.verifyDotFloat ab.1 Z.c ↔
      ∑ i, ab.1 i * (Z.c i + ∑ j, Z.generators[j] i * y j) ≤ ab.2 := by
    intro ab y
    have hswap : ∑ j, LinearSys.verifyDotFloat ab.1 Z.generators[j] * y j =
        ∑ i, ab.1 i * ∑ j, Z.generators[j] i * y j := by
      simp only [LinearSys.verifyDotFloat_real, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hswap, LinearSys.verifyDotFloat_real]
    simp only [mul_add, Finset.sum_add_distrib]
    constructor <;> intro h <;> linarith
  -- the feasible points
  have hfeas : ∀ y, y ∈ L.Feasible ↔ (∀ j, |y j| ≤ 1) ∧
      (fun i => Z.c i + ∑ j, Z.generators[j] i * y j) ∈ P.toSet := by
    intro y
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨fun j => abs_le.mpr ⟨(h3 j).1 _ rfl, (h3 j).2 _ rfl⟩,
        fun ab hab => (hrow ab y).mp (h1 _ (List.mem_map.mpr ⟨ab, hab, rfl⟩))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun row hrow' => ?_, by simp [L, LinearSys.verifyHullProgramFloat],
        fun j => ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
      · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hrow'
        exact (hrow ab y).mpr (h2 ab hab)
      · cases hl; exact (abs_le.mp (h1 j)).1
      · cases hu; exact (abs_le.mp (h1 j)).2
  -- a point of the zonotope, the scalars read as they are
  have hpt : ∀ z : Vec ℝ q, z ∈ Z.toSet ↔ ∃ y : Fin Z.generators.length → ℝ, (∀ j, |y j| ≤ 1) ∧
      ∀ i, z i = Z.c i + ∑ j, Z.generators[j] i * y j :=
    fun z => LinearSys.VerifyZono.mem_toSet_iff hr z
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := (hfeas y).mp hy
    refine ⟨_, ⟨(hpt _).mpr ⟨y, h1, fun i => rfl⟩, h2⟩, ?_⟩
    simp only [hval, mul_add]
  -- back: the factors of the point
  · rintro ⟨z, ⟨hz, hzP⟩, rfl⟩
    obtain ⟨y, h1, h2⟩ := (hpt z).mp hz
    refine ⟨y, (hfeas y).mpr ⟨h1, by rwa [← funext h2]⟩, ?_⟩
    simp only [hval, h2 d, mul_add]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
