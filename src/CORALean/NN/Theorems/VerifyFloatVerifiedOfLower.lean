module

public import CORALean.NN.Operations.VerifyFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The float set-based verification verifies one box whose check (8) excludes its polytope

For one box `[l, u]` and one unsafe polytope of one row, `SetBasedNet.verify` without the attack
first (`attackFirst` false), with batches of at least one set and at least one batch, reports
`VERIFIED` and no point as soon as the check (8) excludes the polytope at the root: the root is the
box's center `(l + u)/2` with the radii `(u - l)/2` (both as the definition rounds them), `Y` is
`enclose` of that zonotope, and the row's lower bound `A c_Y - Σ_g |A G_g| - b`, as the definition
rounds it, is above the margin. The root then opens no polytope, so it has no candidate and no
child, and the queue runs empty in the first batch. It is what
`SetBasedNet.verify_verified_counterexample` runs.

## Inputs
* `enclose` – the network's output zonotope of an input zonotope
* `Φ` – the network's function
* `round32` – rounding to binary32
* `l` – lower end of the box
* `u` – upper end of the box
* `A` – the row of the unsafe polytope
* `b` – its offset
* `pc` – the case of the polytope
* `o` – the options

## Hypotheses
* `ho` – no attack first
* `hbatch` – batches of at least one set
* `hiter` – at least one batch
* `hlow` – the row's lower bound at the root is above the margin

## Conclusion
* the run reports `VERIFIED` and no point
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_verified_of_lower (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (l u : Vec 𝕋 n) (A : Fin 1 → Mat 𝕋 1 k)
    (b : Fin 1 → Vec 𝕋 1) (pc : Fin 1 → ℕ) (o : SetBasedNet.VerifyOptions 𝕋)
    (ho : o.attackFirst = false) (hbatch : 1 ≤ o.batch) (hiter : 1 ≤ o.maxIter)
    (hlow : let Y := enclose ⟨n, fun j => half (addUp (l j) (u j)),
        fun g j => if g = j then half (subUp (u g) (l g)) else zero,
        ⟨fun _ => zero, fun _ => zero⟩⟩
      ltStrict o.margin (subUp (subUp (dotUp Y.c (A 0 0))
        (sumUp fun g : Fin Y.h => absolute (dotUp (Y.G g) (A 0 0)))) (b 0 0)) =
          true) : -- --- CONCL ---
    (SetBasedNet.verify enclose Φ round32 [l] [u] A b pc o).verified = true ∧
      (SetBasedNet.verify enclose Φ round32 [l] [u] A b pc o).falsified =
        none := by -- --- PROOF ---
  -- the root `(x, r)`, its input zonotope, and the check (8) excluding its polytope
  obtain ⟨x, hx⟩ : ∃ x : Vector 𝕋 n, x = Vector.ofFn fun j => half (addUp (l j) (u j)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Vector 𝕋 n, r = Vector.ofFn fun j => half (subUp (u j) (l j)) := ⟨_, rfl⟩
  have hin : SetBasedNet.step_input x r = ⟨n, fun j => half (addUp (l j) (u j)),
      fun g j => if g = j then half (subUp (u g) (l g)) else zero,
      ⟨fun _ => zero, fun _ => zero⟩⟩ := by
    simp only [SetBasedNet.step_input, hx, hr, SetBasedNet.aux_get_ofFn]
  have hex : SetBasedNet.step_excluded 1 o.margin pc
      (SetBasedNet.step_lower A b (enclose (SetBasedNet.step_input x r))) 0 = [true] := by
    rw [hin]
    simp only [SetBasedNet.step_excluded, SetBasedNet.step_lower]
    simp [List.finRange_succ, hlow]
  -- the first batch opens nothing, so its queue runs empty: `VERIFIED`, no point
  have hbat : (SetBasedNet.step_batch enclose Φ round32 [l] [u] A b pc o [(x, r, 0)]).1 = none ∧
      (SetBasedNet.step_batch enclose Φ round32 [l] [u] A b pc o [(x, r, 0)]).2.1 = [] := by
    simp [SetBasedNet.step_batch, hex]
  have hB : ∀ R : SetBasedNet.VerifyRun 𝕋 n k, R.falsified = none →
      (SetBasedNet.step_branch enclose Φ round32 [l] [u] A b pc o R (o.maxIter - 1 + 1)
        [(x, r, 0)]).verified = true ∧
      (SetBasedNet.step_branch enclose Φ round32 [l] [u] A b pc o R (o.maxIter - 1 + 1)
        [(x, r, 0)]).falsified = none := by
    intro R hR
    rw [SetBasedNet.step_branch]
    · simp [hbat, Nat.min_eq_right hbatch, SetBasedNet.step_branch, hR]
    · simp
  -- no attack first: the run is the branch and bound's, decided
  have hm : o.maxIter = (o.maxIter - 1) + 1 := by omega
  unfold SetBasedNet.verify
  simp only [ho, Bool.false_and, Bool.false_eq_true, if_false, List.zip_cons_cons,
    List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    Bool.false_or, Option.isSome_none]
  rw [hm, ← hx, ← hr]
  split
  · exact hB _ rfl
  · rename_i hc
    exact (hc (by simp only [Bool.or_eq_true]; exact Or.inl (hB _ rfl).1)).elim

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
