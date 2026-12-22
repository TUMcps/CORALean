module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.ContainsAt
public import CORALean.ContSet.PolyZonotope.Float.Operations.OfZonotope
public import CORALean.ContSet.PolyZonotope.Float.Operations.Plus
public import CORALean.ContSet.PolyZonotope.Real.Theorems.MonomialPlusELeft
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SubMemResidual
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt

@[expose] public section

/-!
# A point of a zonotope added at the same factor values

The generators of a zonotope added as independent ones follow those of the set, and no factor is
added. So the sum of the point at `a`, `β` and a point of the zonotope is the point of the sum at
`a` and values that begin with `β`.

## Inputs
* `pZ` – polynomial zonotope
* `Z` – zonotope
* `a` – values of the dependent factors
* `β` – values of the independent factors
* `x` – point of the polynomial zonotope
* `z` – point of the zonotope

## Hypotheses
* `hx` – the point is the set's at `a` and `β`
* `hz` – the point is in the zonotope

## Conclusion
* the sum is the sum set's point at `a` and an extension of `β`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.containsAt_plus_ofIndep {pZ : PolyZonotope (Vec 𝕋 n)}
    {Z : Zonotope (Vec 𝕋 n)}
    {a : Fin pZ.p → ℝ} {β : Fin pZ.q → ℝ} {x z : Vec ℝ n}
    (hx : pZ.ContainsAt a β x) (hz : z ∈ Z.toSet) : -- --- CONCL ---
    ∃ γ : Fin Z.h → ℝ,
      (pZ.plus Z.ofIndep).ContainsAt a (Fin.append β γ) (x + z) := by -- --- PROOF ---
  obtain ⟨hβ, e₁, he₁, hx⟩ := hx
  obtain ⟨γ, hγ, e₂, he₂, hz⟩ := Zonotope.mem_toSet_iff_containsAt.mp hz
  refine ⟨γ, ?_⟩
  set r : Vec ℝ n := fun i => toReal (pZ.c i) + toReal (Z.c i) - toReal ((pZ.plus Z.ofIndep).c i)
    with hr
  -- the rounding of the center joins the two error points
  refine ⟨?_, e₁ + e₂ + r, ?_, fun i => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simpa using hβ j
    · simpa using hγ j
  · exact Interval.plus_outer _ _ ⟨e₁ + e₂, Interval.plus_outer _ _ ⟨e₁, he₁, e₂, he₂, rfl⟩,
      r, Interval.sub_mem_residual (fun i => ⟨addDown_le_add _ _, add_le_addUp _ _⟩), rfl⟩
  -- the dependent generators are those of `pZ`, the independent ones side by side
  · have hG : ∑ l : Fin (pZ.plus Z.ofIndep).h, toReal ((pZ.plus Z.ofIndep).G l i)
        * Real.PolyZonotope.monomial (pZ.plus Z.ofIndep).E a l
        = ∑ l, toReal (pZ.G l i) * Real.PolyZonotope.monomial pZ.E a l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : (pZ.plus Z.ofIndep).G l i = pZ.G l i :=
        congrFun (Fin.append_left pZ.G Z.ofIndep.G l) i
      exact congrArg₂ (fun g w => toReal g * w) h1
        (Real.PolyZonotope.monomial_plusE_left pZ.E Z.ofIndep.E a l)
    have hGI : ∑ j : Fin (pZ.q + Z.h), toReal (Fin.append pZ.GI Z.G j i) * Fin.append β γ j
        = (∑ j, toReal (pZ.GI j i) * β j) + ∑ j, toReal (Z.G j i) * γ j := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    refine Eq.trans ?_ (congrArg₂ (fun s t => toReal ((pZ.plus Z.ofIndep).c i) + s + t
      + (e₁ + e₂ + r) i) hG hGI).symm
    simp only [Pi.add_apply, hx i, hz i, hr]
    ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
