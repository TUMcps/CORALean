module

public import CORALean.NN.Operations.CrownNetNodeBound
public import CORALean.NN.Theorems.CrownNetWithNodeBackwardBoundLe

@[expose] public section

/-!
# The bounds of a batch of nodes hold

Every pass's bound is weak duality over the node's inputs, at any slopes and multipliers
(`CrownNet.withNode_backwardBound_le`), and a step keeps the better of two bounds.

## Inputs
* `F` – the chain
* `A` – the rows
* `b` – their offsets
* `x₀` – the box's center
* `r` – the box's radius
* `o` – the options
* `x` – a point of the box
* `y` – its output
* `steps` – the number of steps
* `nodes` – the nodes

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain traces `x` to `y`

## Conclusion
* each node comes back with its signs, and its rows' bounds hold at `y` if the point lies in it
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem CrownBab.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- A pass keeps a bound that holds: its own holds at the inputs of the node. -/
private theorem CrownNet.aux_pass (F : CrownNet 𝕋 n k) (σ : List (Array SignType)) (Λ : Vec 𝕋 k)
    (d : 𝕋) (x₀ r : Vec 𝕋 n) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) (hσ : F.Meets σ x)
    (first : Bool) (R : CrownBab.Row 𝕋 n)
    (hR : first = false → toReal R.best ≤ ∑ j, toReal (Λ j) * y j - toReal d) : -- --- CONCL ---
    toReal (F.step_pass σ Λ d x₀ r first R).best ≤
      ∑ j, toReal (Λ j) * y j - toReal d := by -- --- PROOF ---
  have hb := F.withNode_backwardBound_le σ (R.αs.map (·.1)) (R.βs.map (·.1)) Λ x₀ r hx h hσ
  have hd := subDown_le_sub
    ((F.withNode σ (R.αs.map (·.1)) (R.βs.map (·.1))).backwardBound Λ x₀ r) d
  simp only [CrownNet.step_pass]
  split_ifs with hc
  · exact hd.trans (by linarith)
  · exact hR (by simp_all)


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.nodeBound_holds (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K)
    (x₀ r : Vec 𝕋 n) (o : CrownBab.Options 𝕋) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) (steps : ℕ)
    (nodes : List (CrownBab.Node 𝕋 n K)) : -- --- CONCL ---
    List.Forall₂ (fun N M : CrownBab.Node 𝕋 n K => (M.signs = N.signs ∧ M.best = N.best) ∧
      (F.Meets M.signs x → ∀ i, toReal (M.rows.get i).best ≤
        ∑ j, toReal (A i j) * y j - toReal (b i)))
      nodes (F.nodeBound A b x₀ r o steps nodes) := by -- --- PROOF ---
  unfold CrownNet.nodeBound
  extract_lets pass start
  refine List.foldlRecOn (List.range steps) _ (motive := fun S => List.Forall₂
    (fun N M : CrownBab.Node 𝕋 n K => (M.signs = N.signs ∧ M.best = N.best) ∧
      (F.Meets M.signs x → ∀ i, toReal (M.rows.get i).best ≤
        ∑ j, toReal (A i j) * y j - toReal (b i))) nodes S) ?_ fun S hS t _ => ?_
  · -- the first pass
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    refine fun N _ => ⟨⟨rfl, rfl⟩, fun hin i => ?_⟩
    simp only [pass, CrownBab.aux_get_ofFn]
    exact F.aux_pass _ _ _ x₀ r hx h hin true _ (by simp)
  · -- a step, if there is one
    split_ifs
    · exact hS
    · rw [List.forall₂_map_right_iff]
      refine hS.imp fun N M ⟨hs, hb⟩ => ⟨hs, fun hin i => ?_⟩
      simp only [pass, CrownBab.aux_get_ofFn]
      exact F.aux_pass _ _ _ x₀ r hx h hin false _ fun _ => hb hin i

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
