module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.Tracks
public import CORALean.ContSet.PolyZonotope.Float.Operations.AppendImage
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffContainsAt
public import CORALean.ContSet.Interval.Float.Theorems.AppendToSet

@[expose] public section

/-!
# The stacked set holds a point and its image

At the factor values of a state `x`, the image `Y` holds `f x` with the monomials and the first
independent values of `x`. So the stacked set holds `[x; f x]` at one choice of the factors, the
independent generators that `Y` adds being zero in the rows of the state.

## Inputs
* `X` – polynomial zonotope
* `Y` – image of the polynomial zonotope
* `f` – map

## Hypotheses
* `hf` – the image tracks the map over the polynomial zonotope

## Conclusion
* every point of `X` stacked with its image lies in the stacked set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.appendImage_mem {X : PolyZonotope (Vec 𝕋 n)} {Y : PolyZonotope (Vec 𝕋 m)}
    {f : Vec ℝ n → Vec ℝ m} (hf : X.Tracks Y f) : -- --- CONCL ---
    ∀ J ∈ X.appendImage Y, ∀ x ∈ X.toSet,
      (Fin.append x (f x) : Vec ℝ (n + m)) ∈ J.toSet := by -- --- PROOF ---
  intro J hJ x hx
  obtain ⟨hh, hq, H⟩ := hf
  obtain ⟨a, β, ha, hβ⟩ := PolyZonotope.mem_toSet_iff_containsAt.mp hx
  obtain ⟨a', γ, -, hE, hγ, hy⟩ := H a β x ha hβ
  simp only [Option.mem_def, PolyZonotope.appendImage, dif_pos (And.intro hh hq),
    Option.some.injEq] at hJ
  subst hJ
  obtain ⟨-, eX, heX, hxX⟩ := hβ
  obtain ⟨hγ1, eY, heY, hxY⟩ := hy
  refine PolyZonotope.mem_toSet_iff_containsAt.mpr
    ⟨a, γ, ha, hγ1, Fin.append eX eY, ?_, fun i => ?_⟩
  -- the error boxes side by side
  · rw [Interval.append_toSet]
    exact ⟨(eX, eY), ⟨heX, heY⟩, rfl⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    -- the state rows: the independent generators of `X` are the first, the others are zero
    · have hsum : ∑ j : Fin Y.q, toReal ((if hj : j.val < X.q then X.GI ⟨j.val, hj⟩ else
          fun _ => zero) i) * γ j = ∑ j, toReal (X.GI j i) * β j := by
        refine (Fintype.sum_of_injective (Fin.castLE hq) (Fin.castLE_injective hq) _ _ ?_ ?_).symm
        · intro j hj
          have hjX : ¬ j.val < X.q := fun hlt => hj ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
          simp [hjX, toReal_zero]
        · intro j
          simp [hγ j]
      simp only [Fin.append_left]
      rw [hsum, hxX i]
    -- the output rows: the dependent generators of `Y` at the same monomials
    · have hdep : ∑ l : Fin X.h, toReal (Y.G (Fin.cast hh l) i)
          * Real.PolyZonotope.monomial X.E a l
          = ∑ l, toReal (Y.G l i) * Real.PolyZonotope.monomial Y.E a' l :=
        Fintype.sum_equiv (finCongr hh) _ _ fun l => by
          rw [← hE l]; rfl
      simp only [Fin.append_right]
      rw [hdep, hxY i]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
