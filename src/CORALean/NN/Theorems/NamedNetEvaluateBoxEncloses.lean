module

public import CORALean.NN.Layers.Theorems.GuardedNameRangeMem
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.NN.Layers.Theorems.ActivationNameRangeMem
public import CORALean.NN.Operations.NamedNetEvaluateBox
public import CORALean.NN.Operations.NamedNetNetwork

@[expose] public section

/-!
# The outputs of a network lie in `evaluateBox`'s box

At every point of the box the exact network, its weights read as reals and its activations the
functions of their names, has its output in the box that `NamedNet.evaluateBox` returns. The box of
one point holds the network's value there.

## Inputs
* `d` – reduction depth of the elementary functions
* `n` – the inputs
* `k` – the outputs
* `G` – the network
* `X` – box of inputs
* `x` – point

## Hypotheses
* `hx` – `x` lies in the box

## Conclusion
* the exact output at `x` lies in every box returned
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `x` lies in the box `I`, end by end. -/
private def NamedNet.aux_In {n : ℕ} (I : Interval (Vec 𝕋 n)) (x : Vec ℝ n) : Prop :=
  ∀ i, toReal (I.inf i) ≤ x i ∧ x i ≤ toReal (I.sup i)

omit [ToRat 𝕋] in
/-- A map takes a point of a box into the range. -/
private theorem NamedNet.aux_map {m n : ℕ} (M : Mat 𝕋 m n) {I : Interval (Vec 𝕋 n)} {x : Vec ℝ n}
    (h : aux_In I x) : aux_In (step_map M I) fun i => ∑ j, toReal (M i j) * x j := fun i =>
  have hj := fun j => Interval.mul_between_corners (le_refl (toReal (M i j))) le_rfl (h j).1 (h j).2
  ⟨(sumDown_le_sum _).trans (Finset.sum_le_sum fun j _ => (hj j).1),
   (Finset.sum_le_sum fun j _ => (hj j).2).trans (sum_le_sumUp _)⟩

omit [ToRat 𝕋] in
/-- The sum lies in the sum of the boxes. -/
private theorem NamedNet.aux_add {m : ℕ} {I J : Interval (Vec 𝕋 m)} {x y : Vec ℝ m}
    (hx : aux_In I x) (hy : aux_In J y) : aux_In (step_add I J) fun i => x i + y i := by
  intro i
  rw [step_add, Interval.materialise_eq]
  exact ⟨(addDown_le_add _ _).trans (add_le_add (hx i).1 (hy i).1),
    (add_le_add (hx i).2 (hy i).2).trans (add_le_addUp _ _)⟩

omit [ToRat 𝕋] in
/-- The residuals, one after the other. -/
private theorem NamedNet.aux_residuals {Γ : List ℕ} {m : ℕ}
    {E : GraphEnv ℐ𝒱[𝕋] Γ} {e : GraphEnv (Vec ℝ) Γ}
    (hE : ∀ i, aux_In (E i) (e i)) (rs : List (GraphResidual 𝕋 Γ m)) : -- --- CONCL ---
    ∀ {I : Interval (Vec 𝕋 m)} {x : Vec ℝ m}, aux_In I x →
      aux_In (rs.foldl (fun I r => step_add I (step_map r.R (E r.src))) I) fun i =>
        x i + (rs.map fun r => ∑ j, toReal (r.R i j) * e r.src j).sum := by -- --- PROOF ---
  induction rs with
  | nil => intro I x h; simpa using h
  | cons r rs ih =>
    intro I x h
    have h' := ih (aux_add h (aux_map r.R (hE r.src)))
    simpa only [List.map_cons, List.sum_cons, List.foldl_cons, add_assoc] using h'

omit [ToRat 𝕋] in
/-- The layer's input lies in its box. -/
private theorem NamedNet.aux_linear {Γ : List ℕ} {m : ℕ} (L : NamedLayer 𝕋 Γ m)
    {E : GraphEnv ℐ𝒱[𝕋] Γ} {e : GraphEnv (Vec ℝ) Γ}
    (hE : ∀ i, aux_In (E i) (e i)) : aux_In (step_linear L E) fun i =>
      ∑ j, toReal (L.W i j) * e L.src j + toReal (L.b i) +
        (L.residuals.map fun r => ∑ j, toReal (r.R i j) * e r.src j).sum :=
  aux_residuals hE L.residuals (aux_add (y := fun i => toReal (L.b i)) (aux_map L.W (hE L.src))
    fun _ => ⟨le_rfl, le_rfl⟩)

/-- An entry of a vector built entry by entry. -/
private theorem NamedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

omit [ToRat 𝕋] in
/-- A box of ranges holds every point whose entries the ranges hold. -/
private theorem NamedNet.aux_ranges {m : ℕ} (r : Fin m → Option (Interval 𝕋)) {y : Vec ℝ m}
    (hr : ∀ i, ∀ K ∈ r i, toReal K.inf ≤ y i ∧ y i ≤ toReal K.sup) : -- --- CONCL ---
    ∀ J ∈ step_ranges r, aux_In J y := by -- --- PROOF ---
  intro J hJ
  simp only [step_ranges, Option.mem_def] at hJ
  split_ifs at hJ with hs
  cases hJ
  intro i
  have hi := List.all_eq_true.mp hs i (List.mem_finRange i)
  rw [aux_get_ofFn] at hi
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hi
  -- the stored entry is the neuron's range
  have e : ((Vector.ofFn r).map fun o => o.getD ⟨zero, zero⟩).get i = K := by
    simp only [Vector.get, Vector.toArray_map, Vector.toArray_ofFn, Fin.val_cast,
      Array.getElem_map, Array.getElem_ofFn]
    rw [hK]
    rfl
  dsimp only
  rw [e]
  exact hr i K hK

/-- The activation. -/
private theorem NamedNet.aux_activate (d : ℕ) {m : ℕ} (a : NamedAct m)
    {I : Interval (Vec 𝕋 m)} {x : Vec ℝ m} (h : aux_In I x) : -- --- CONCL ---
    ∀ J ∈ step_activate d a I, aux_In J (a.real.apply x) := by -- --- PROOF ---
  intro J hJ
  cases a with
  -- every neuron has a range, which holds its value
  | elementwise f =>
    exact aux_ranges _ (fun i => (f i).range_mem d (h i).1 (h i).2) J hJ
  | guarded f =>
    exact aux_ranges _ (fun i => (f i).range_mem d 60 (h i).1 (h i).2) J hJ
  -- the product of the halves, then zeros
  | product n =>
    simp only [step_activate, Option.mem_def, Option.some.injEq] at hJ
    subst hJ
    rw [step_product, Interval.materialise_eq]
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.addCases_left, NamedAct.real, Real.GraphAct.apply]
      exact Interval.mul_between_corners (h _).1 (h _).2 (h _).1 (h _).2
    · simp only [Fin.addCases_right, NamedAct.real, Real.GraphAct.apply, toReal_zero]
      exact ⟨le_rfl, le_rfl⟩

/-- The layers, one after the other. -/
private theorem NamedNet.aux_run (d : ℕ) {Γ : List ℕ} {k : ℕ}
    (G : NamedNet 𝕋 Γ k) : -- --- CONCL ---
    ∀ {E : GraphEnv ℐ𝒱[𝕋] Γ} {e : GraphEnv (Vec ℝ) Γ},
      (∀ i, aux_In (E i) (e i)) → ∀ Y
        ∈ G.step_run d E, aux_In Y (G.network.eval e) := by -- --- PROOF ---
  induction G with
  | done =>
    intro E e hE Y hY
    cases hY
    exact hE _
  -- the outputs so far and the layer's
  | layer L rest ih =>
    intro E e hE Y hY
    rw [step_run] at hY
    split at hY
    · rename_i I hI
      refine ih (fun i => ?_) Y hY
      refine Fin.cases ?_ (fun i => hE i) i
      have h := aux_activate d L.act (aux_linear L hE) I hI
      have e₀ : (fun i => ∑ j, toReal (L.W i j) * e L.src j + toReal (L.b i) +
          (L.residuals.map fun r => ∑ j, toReal (r.R i j) * e r.src j).sum) =
          Real.GraphLayer.preact (Γ := _) ⟨L.src, toRealMat L.W, toRealVec L.b,
            L.residuals.map fun r => ⟨r.src, toRealMat r.R⟩, L.act.real⟩ e := by
        funext i
        simp only [Real.GraphLayer.preact, List.map_map, Function.comp_def, toRealMat, toRealVec]
      rw [e₀] at h
      exact h
    · cases hY


-- =======================================  MAIN THEOREM  ======================================= --

theorem NamedNet.evaluateBox_encloses (d : ℕ) {n k : ℕ} (G : NamedNet 𝕋 [n] k)
    (X : Interval (Vec 𝕋 n)) {x : Vec ℝ n} (hx : x ∈ X.toSet) :
    ∀ Y ∈ G.evaluateBox d X, G.network.eval (GraphEnv.cons x fun i => i.elim0) ∈ Y.toSet := by
  intro Y hY
  refine NamedNet.aux_run d G (fun i => ?_) Y hY
  refine Fin.cases ?_ (fun i => i.elim0) i
  exact hx

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
