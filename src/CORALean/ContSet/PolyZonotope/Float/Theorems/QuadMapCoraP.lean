module

public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadMapCora

@[expose] public section

/-!
# `PolyZonotope.quadMapCora` keeps the factors: `quadMapCora_p`

Every step of `quadMapCora` (the products, CORA's constructor, the folding of the constants) keeps
the number of factors, so the constraints of a constrained polynomial zonotope can stay on them
(`ConPolyZono.quadMapCora`).

## Inputs
* `Q` – quadratic form per output coordinate
* `order` – column order of CORA's constructor
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the result has the factors of `pZ`
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `quadMapCora` keeps the factors of the set. -/
theorem PolyZonotope.quadMapCora_p (Q : Fin m → Mat 𝕋 n n)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    (pZ.quadMapCora Q order).p = pZ.p := by -- --- PROOF ---
  have hf : ∀ P : PolyZonotope (Vec 𝕋 m), P.foldConstants.p = P.p := fun _ => rfl
  have hm : ∀ P : PolyZonotope (Vec 𝕋 m), P.materialise.p = P.p := fun _ => rfl
  have hk : ∀ (P : PolyZonotope (Vec 𝕋 m)) k idx, (P.pick k idx).p = P.p := fun _ _ _ => by
    unfold PolyZonotope.pick
    split <;> rfl
  have hc : ∀ (P : PolyZonotope (Vec 𝕋 m)) o, (P.construct o).p = P.p := fun P _ => by
    have hg : ∀ X : PolyZonotope (Vec 𝕋 m), X.compactGens.p = X.p := fun _ => rfl
    unfold PolyZonotope.construct
    simp only [hk, hg]
  unfold PolyZonotope.quadMapCora
  split_ifs
  · rfl
  · simp only [hf, hm, hc]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
