module

public import CORALean.NN.Operations.GraphNetRootSafe
public import CORALean.NN.Theorems.EvaluateGraphEncloses
public import CORALean.NN.Theorems.SetBasedNetExcludedEqFalse
public import CORALean.NN.Theorems.SetBasedNetRowLowerBoundsLe
public import CORALean.NN.Theorems.SetBasedNetCenterBoxHolds
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii

@[expose] public section

/-!
# A box whose root check excludes every polytope has no unsafe input

The box is inside the zonotope whatever inputs have a generator, the others' radii being in the
error box (`Zonotope.containsAt_ofRadii`); the network's zonotope holds its output
(`GraphNet.evaluateGraph_encloses`), so the rows' lower bounds hold at it.

## Inputs
* `k` – the outputs
* `F` – the network
* `R` – the real network
* `A` – rows of the unsafe polytopes, `P` polytopes of `K` rows
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `lo` – lower ends of the box
* `hi` – upper ends of the box
* `c` – the box's case
* `z` – an input of the box
* `p` – a polytope of the case

## Hypotheses
* `hF` – the layers of `F` enclose those of `R`
* `h` – the check excludes every polytope of the case
* `hz` – `z` is in the box
* `hpc` – `p` is of the case

## Conclusion
* a row of `p` is above the margin at the output of `z`
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n K P : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphNet.rootSafe_sound {k : ℕ} {F : GraphNet 𝕋 [n] k} {R : Real.GraphNet [n] k}
    (hF : F.Images R) {A : Fin P → Mat 𝕋 K k} {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ} {margin : 𝕋}
    {lo hi : Vec 𝕋 n} {c : ℕ} (h : F.rootSafe A b pc margin lo hi c = true) {z : Vec ℝ n}
    (hz : ∀ j, toReal (lo j) ≤ z j ∧ z j ≤ toReal (hi j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal margin < ∑ j, toReal (A p i j) * R.eval (GraphEnv.cons z fun i => i.elim0) j -
      toReal (b p i) := by -- --- PROOF ---
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  unfold GraphNet.rootSafe at h
  dsimp only at h
  obtain ⟨hdom, h⟩ := Bool.and_eq_true_iff.mp h
  -- the box is in the zonotope, so the output is in the network's
  have hget : ∀ (v : Vec 𝕋 n) j, (Vector.ofFn v).get j = v j := fun v j => by
    rw [Vector.get]; simp
  have hbox := SetBasedNet.centerBox_holds (Vector.ofFn lo) (Vector.ofFn hi)
  set B := SetBasedNet.centerBox (Vector.ofFn lo) (Vector.ofFn hi)
  set gens := (List.finRange n).filter fun j => ltStrict zero (B.2.get j)
  obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens B.1 B.2 (x := z) fun j => by
    have := hbox j
    rw [hget, hget] at this
    rw [abs_le]
    constructor <;> linarith [(hz j).1, (hz j).2]
  have hY := GraphNet.evaluateGraph_encloses hF (Zonotope.ofRadii gens B.1 B.2)
    (Zonotope.mem_toSet_iff_containsAt.mpr ⟨_, hX⟩) hdom
  rw [← Zonotope.materialise_eq (F.evaluateGraph _)] at hY
  obtain ⟨γ, hγ⟩ := Zonotope.mem_toSet_iff_containsAt.mp hY
  -- so `p` is not excluded
  have he := SetBasedNet.excluded_eq_false margin pc _ hpc fun i =>
    (SetBasedNet.rowLowerBounds_le A b _ p i hγ).trans (hcon i)
  rw [List.getD_eq_getElem?_getD] at he
  have hlen : p.val < (SetBasedNet.excluded K margin pc
      (SetBasedNet.rowLowerBounds A b (F.evaluateGraph
        (Zonotope.ofRadii gens B.1 B.2)).materialise) c).length := by
    simp [SetBasedNet.excluded]
  rw [List.getElem?_eq_getElem hlen, Option.getD_some] at he
  have := List.all_eq_true.mp h _ (List.getElem_mem hlen)
  rw [he] at this
  exact absurd this (by simp)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
