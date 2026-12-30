module

public import CORALean.Global.Float.SumTreeLeRaised
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The computed upper end of a set holds it

The set `{c + G β + p : |β| ≤ 1, |p| ≤ ρ}` reaches up to `c + Σ |G| + ρ`. This sum is computed to
nearest in any order; raised by the outward error of the sizes `|c| + Σ |G| + ρ`, it is an upper
bound of every point. The lower end is the upper end of the negated set.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of generators
* `c` – center
* `ρ` – radius
* `G` – generators
* `s` – order of the end's sum
* `r` – order of the sizes' sum
* `v` – computed end before it is raised
* `M` – computed sizes
* `e` – computed error
* `v'` – computed raised end
* `β` – factors
* `z` – point of the set

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the set has few enough generators for the formula
* `hρ` – the radius is not negative
* `hs` – the end sums the center, the sizes of the generators and the radius
* `hr` – the sizes sum the same terms, with the size of the center
* `hv` – the end is computed
* `hM` – the sizes are computed
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = N = q + 3`, up to its own rounding and a flush to
  zero
* `hM0` – the computed sizes are not negative
* `hv'` – `v'` is `v + e`, rounded
* `hβ` – the factors are in `[-1, 1]`
* `hz` – the point is within the radius of `c + G β`

## Conclusion
* the point is at most the raised end
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardUpperEnd_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q : ℕ}
    (hk : (((q + 3 : ℕ) : ℝ) + 4) * u ≤ 1 / 1024) {c ρ : ℝ} {G : Fin q → ℝ} (hρ : 0 ≤ ρ)
    {s r : SumTree (Option (Option (Fin q)))} (hs : s.leaves.Perm Finset.univ.toList)
    (hr : r.leaves.Perm Finset.univ.toList) {v M e v' : ℝ}
    (hv : s.IsComputed u η (fun i => i.elim c fun j => j.elim ρ fun l => |G l|) v)
    (hM : r.IsComputed u η (fun i => i.elim |c| fun j => j.elim ρ fun l => |G l|) M)
    (he : 1023 / 1024 * (2 * (((q + 3 : ℕ) : ℝ) + 4) * u * M + 4 * ((q + 3 : ℕ) : ℝ) * η) - η ≤ e)
    (hM0 : 0 ≤ M) (hv' : |v' - (v + e)| ≤ u * |v + e| + η) {β : Fin q → ℝ} (hβ : ∀ l, |β l| ≤ 1)
    {z : ℝ} (hz : |z - (c + ∑ l, G l * β l)| ≤ ρ) : -- --- CONCL ---
    z ≤ v' := by -- --- PROOF ---
  -- a sum over all terms, in any order
  have all : ∀ {t : SumTree (Option (Option (Fin q)))}, t.leaves.Perm Finset.univ.toList →
      ∀ f : Option (Option (Fin q)) → ℝ,
      (t.leaves.map f).sum = f none + (f (some none) + ∑ l, f (some (some l))) := fun h f => by
    rw [(h.map f).sum_eq, Finset.sum_map_toList, Fintype.sum_option, Fintype.sum_option]
  have ls : s.leaves.length = q + 2 := by simp [hs.length_eq]
  have lr : r.leaves.length = q + 2 := by simp [hr.length_eq]
  have hy : ∀ i : Option (Option (Fin q)), 0 ≤ i.elim |c| fun j => j.elim ρ fun l => |G l|
    | none => abs_nonneg _ | some none => hρ | some (some _) => abs_nonneg _
  -- the raised sum is at least the exact end
  have key := SumTree.sum_le_raised hu hη hk hv (by omega) (by omega) hM hy (by omega) (by omega)
    (by
      rw [all hs, all hr]
      simp only [Option.elim, abs_of_nonneg hρ, abs_abs]
      exact le_rfl) he hM0 hv'
  rw [all hs] at key
  simp only [Option.elim] at key
  -- a point is at most the exact end
  have h1 : ∑ l, G l * β l ≤ ∑ l, |G l| := Finset.sum_le_sum fun l _ => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ l)
  have h2 := (abs_le.1 hz).2
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
