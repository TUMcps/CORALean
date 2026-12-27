module

public import CORALean.ContSet.ConPolyZono.Float.Operations.EncloseShared
public import CORALean.ContSet.ConPolyZono.Float.Theorems.MemNominalSet
public import CORALean.ContSet.PolyLevelSet.Float.Theorems.MemPadVarsIff
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.EncloseSharedFiber

@[expose] public section

/-!
# The enclosure of two constrained polynomial zonotopes over the same factors

At factors that satisfy the constraints, the combined points of the two polynomial parts lie in the
enclosure of the parts at these factors and the new one (`PolyZonotope.encloseShared_fiber`), and
the constraints hold as they did. With the weights one and zero these are the points of the sets.

## Inputs
* `cPZ` – first constrained polynomial zonotope
* `pZ` – polynomial part of the second one
* `order` – order of equal exponent columns
* `a` – value of the shared factors
* `x` – point of the first set at that value
* `y` – point of the second set at that value
* `lam` – weight of the first point

## Hypotheses
* `hp` – both have the same number of factors
* `hh` – both have the same number of dependent generators
* `hE` – both have the same exponent matrix
* `ha` – the factors lie in the unit box
* `hs` – the factors satisfy the constraints
* `hx` – the first point is one of the first set at `a`
* `hy` – the second point is one of the second set at `a`
* `hlam` – the weight lies in `[0, 1]`

## Conclusion
* the combined point lies in the enclosure
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConPolyZono.encloseShared_outer (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n))
    (pZ : PolyZonotope (Vec 𝕋 n)) (order : ℕ → Array (Array ℕ) → Array ℕ) (hp : pZ.p = cPZ.p)
    (hh : pZ.h = cPZ.h) (hE : HEq pZ.E cPZ.E) {a : Fin cPZ.p → ℝ} (ha : ∀ k, |a k| ≤ 1)
    (hs : a ∈ cPZ.cons.toSet) {x y : Vec ℝ n} (hx : x ∈ cPZ.polyZonotope.fiber a)
    (hy : y ∈ pZ.fiber fun k => a (Fin.cast hp k)) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : -- --- CONCL ---
    lam • x + (1 - lam) • y ∈ (cPZ.encloseShared pZ order hh).toSet := by -- --- PROOF ---
  -- the new factor stays in its box
  have hb : ∀ k : Fin (cPZ.p + 1),
      |(Fin.snoc a (2 * lam - 1) : Fin (cPZ.p + 1) → ℝ) k| ≤ 1 := fun k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simpa using abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    · simpa using ha k'
  -- the point of the polynomial parts' enclosure at these factors
  obtain ⟨β, hβ, e, he, heq⟩ := PolyZonotope.construct_fiber _ order hb
    (PolyZonotope.encloseShared_fiber cPZ.polyZonotope pZ hp hh hE ha hx hy hlam)
  rw [heq]
  refine Set.add_mem_add (ConPolyZono.mem_nominalSet_iff.mpr
    ⟨Fin.snoc a (2 * lam - 1), β, hb, hβ, ?_, fun i => ?_⟩) he
  swap
  · -- the construction keeps the factors
    refine congrArg (fun s : ℝ => toReal _ + s + _) (Finset.sum_congr rfl fun l _ => ?_)
    refine congrArg (toReal _ * ·) ?_
    exact (Fintype.prod_equiv (finCongr (PolyZonotope.construct_p _ order)) _ _ fun k => rfl)
  -- the constraints read the shared factors
  refine (PolyLevelSet.mem_padVars_iff _ _ _).mpr ⟨?_, fun k => ?_⟩
  · convert hs using 1
    funext k
    exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ k
  · have := abs_le.mp (hb (Fin.natAdd cPZ.p k))
    show toReal (neg one : 𝕋) ≤ _ ∧ _ ≤ toReal (one : 𝕋)
    rwa [toReal_neg, toReal_one]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
