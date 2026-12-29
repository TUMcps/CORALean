module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic

@[expose] public section

/-!
# The entries of `Zonotope.reshape`

## Inputs
* `Z` – matrix zonotope of shape `(m, n)`
* `i` – row of the result
* `j` – column of the result
* `i'` – row of the argument
* `j'` – column of the argument

## Hypotheses
* `h` – the two shapes hold as many entries
* `hk` – `i + q * j = i' + m * j'`: the entries stand at one position, read column by column

## Conclusion
* entry `(i, j)` of the center and of every generator of the result is entry `(i', j')` of the
  argument
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} {m n q p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.reshape_apply (h : n * m = p * q) (Z : Zonotope (Mat 𝕋 m n)) (i : Fin q)
    (j : Fin p) (i' : Fin m) (j' : Fin n)
    (hk : i.val + q * j.val = i'.val + m * j'.val) : -- --- CONCL ---
    (Z.reshape h).c i j = Z.c i' j' ∧
      ∀ (l : Fin (Z.reshape h).h) (l' : Fin Z.h), l.val = l'.val →
        (Z.reshape h).G l i j = Z.G l' i' j' := by -- --- PROOF ---
  -- the shape of the vector does not matter for what it stores
  have key : ∀ (N : ℕ) (e : n * m = N) (k : Fin N) (k' : Fin (n * m)), k.val = k'.val →
      (e ▸ Z.vec : Zonotope (Vec 𝕋 N)).c k = Z.vec.c k' ∧
      (e ▸ Z.vec : Zonotope (Vec 𝕋 N)).h = Z.h ∧
      ∀ (l : Fin (e ▸ Z.vec : Zonotope (Vec 𝕋 N)).h) (l' : Fin Z.h), l.val = l'.val →
        (e ▸ Z.vec : Zonotope (Vec 𝕋 N)).G l k = Z.vec.G l' k' := by
    rintro N rfl k k' hkk
    obtain rfl : k = k' := Fin.ext hkk
    refine ⟨rfl, rfl, fun l l' hl => ?_⟩
    obtain rfl : l = l' := Fin.ext hl
    rfl
  -- the two positions in the vector agree
  have hpos : (finProdFinEquiv (j, i)).val = (finProdFinEquiv (j', i')).val := by
    simpa only [finProdFinEquiv_apply_val] using hk
  obtain ⟨hc, -, hG⟩ := key _ h (finProdFinEquiv (j, i)) (finProdFinEquiv (j', i')) hpos
  -- the center, then the generators
  refine ⟨?_, fun l l' hl => ?_⟩
  · show (h ▸ Z.vec : Zonotope (Vec 𝕋 (p * q))).c (finProdFinEquiv (j, i)) = _
    rw [hc]
    show Z.c (finProdFinEquiv.symm (finProdFinEquiv (j', i'))).2
      (finProdFinEquiv.symm (finProdFinEquiv (j', i'))).1 = _
    rw [Equiv.symm_apply_apply]
  · show (h ▸ Z.vec : Zonotope (Vec 𝕋 (p * q))).G l (finProdFinEquiv (j, i)) = _
    rw [hG l l' hl]
    show Z.G l' (finProdFinEquiv.symm (finProdFinEquiv (j', i'))).2
      (finProdFinEquiv.symm (finProdFinEquiv (j', i'))).1 = _
    rw [Equiv.symm_apply_apply]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
