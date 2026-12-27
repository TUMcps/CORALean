module

public import CORALean.ContDynamics.LinearARX.Operations.ReachFloat
public import CORALean.ContDynamics.LinearARX.Operations.Simulate
public import CORALean.ContDynamics.LinearARX.Theorems.GeneralOutputFloatOuter
public import CORALean.ContDynamics.LinearARX.Theorems.MemSimulateFloat
public import CORALean.ContDynamics.LinearARX.Theorems.StackSimulateZero
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointIn
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesIntervalMatStoredOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ProjectOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The reachable sets of an ARX system hold every run

A run minus the run of the centers is given by the general output model applied to the deviations
(`generalOutputFloat_outer`), each of which lies in its zonotope; the run of the centers lies in the
box of `simulateFloat`.

## Inputs
* `sys` – ARX system
* `Y₀` – set of the first `p` outputs
* `U` – set of the inputs around the given signal
* `u` – given input signal
* `y` – outputs of a run
* `v` – inputs of the run
* `k` – time point

## Hypotheses
* `h₀` – the first outputs lie in their set
* `hv` – every input lies in the set around the given one
* `hy` – the run follows the model

## Conclusion
* the output lies in the set of its time point
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic ContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sum of members lies in the sum of the zonotopes. -/
private theorem aux_add_mem {Z₁ Z₂ : Zonotope (Vec 𝕋 q)} {x y : Vec ℝ q} (hx : x ∈ Z₁.toSet)
    (hy : y ∈ Z₂.toSet) : x + y ∈ (Z₁ ⊞ Z₂).toSet :=
  Plus.plus_outer (S := Zonotope (Vec 𝕋 q)) _ _ (Set.add_mem_add hx hy)

/-- The deviation of an input from the input of the centers. -/
private theorem aux_deviation_mem {U : Zonotope (Vec 𝕋 m)} {u : ℕ → Vec 𝕋 m} {j : ℕ} {x : Vec ℝ m}
    (hx : x ∈ U.toSet) : -- --- CONCL ---
    toRealVec (u j) + x - toRealVec (LinearARX.step_centerInput U u j)
      ∈ (LinearARX.step_inputDeviation U u j).toSet := by -- --- PROOF ---
  obtain ⟨g, hg, e, he, hge⟩ := Zonotope.sub_center_mem_recenter hx
  -- what the center was rounded by joins the error box
  refine ⟨g, hg, e + (toRealVec (u j) + toRealVec U.c
    - toRealVec (LinearARX.step_centerInput U u j)), ?_, ?_⟩
  · refine Interval.plus_outer _ _ (Set.add_mem_add he fun i => ?_)
    show toReal (FloatOps.zero : 𝕋)
        ≤ toReal (u j i) + toReal (U.c i) - toReal (addDown (u j i) (U.c i))
      ∧ toReal (u j i) + toReal (U.c i) - toReal (addDown (u j i) (U.c i))
        ≤ toReal (maximum FloatOps.zero (subUp (addUp (u j i) (U.c i)) (addDown (u j i) (U.c i))))
    have h1 := addDown_le_add (u j i) (U.c i)
    have h2 := add_le_addUp (u j i) (U.c i)
    have h3 := sub_le_subUp (addUp (u j i) (U.c i)) (addDown (u j i) (U.c i))
    rw [toReal_zero, toReal_maximum]
    exact ⟨by linarith, le_max_of_le_right (by linarith)⟩
  · have hge : g + e = x - toRealVec U.c := hge
    show g + (e + _) = _
    rw [← add_assoc, hge]
    abel

/-- The fold over the inputs holds the sum of the mapped deviations. -/
private theorem aux_foldl_mem {D : ℕ → Interval (Mat 𝕋 q m)} {R : ℕ → Mat ℝ q m}
    (hR : ∀ j, R j ∈ (D j).toSet) {V : ℕ → Zonotope (Vec 𝕋 m)} {d : ℕ → Vec ℝ m}
    (hd : ∀ j, d j ∈ (V j).toSet) (l : List ℕ) : -- --- CONCL ---
    ∀ {S : Zonotope (Vec 𝕋 q)} {x : Vec ℝ q}, x ∈ S.toSet →
      x + (l.map fun j => R j *ᵥ d j).sum ∈ (l.foldl (fun S j =>
        (S ⊞ Zonotope.mtimesIntervalMatStored (D j) (V j)).materialise) S).toSet
    := by -- --- PROOF ---
  induction l with
  | nil => intro S x h; simpa using h
  | cons j l ih =>
    intro S x h
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    refine ih ?_
    show _ ∈ (Zonotope.materialise _).toSet
    rw [Zonotope.materialise_eq]
    exact aux_add_mem h (Zonotope.mtimesIntervalMatStored_outer _ _ (hR j) (hd j))


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearARX.reachFloat_outer (sys : LinearARX 𝕋 q m p) {Y₀ : Zonotope (Vec 𝕋 (p * q))}
    {U : Zonotope (Vec 𝕋 m)} {u : ℕ → Vec 𝕋 m} {y : ℕ → Vec ℝ q} {v : ℕ → Vec ℝ m}
    (h₀ : LinearARX.stack p y 0 ∈ Y₀.toSet)
    (hv : ∀ j, v j - toRealVec (u j) ∈ U.toSet)
    (hy : ∀ k, p ≤ k → y k = ∑ i : Fin p, toRealMat (sys.Abar i) *ᵥ y (k - (i + 1))
      + ∑ j : Fin (p + 1), toRealMat (sys.Bbar j) *ᵥ v (k - j)) (k : ℕ) : -- --- CONCL ---
    y k ∈ (sys.reachFloat Y₀ U u k).toSet := by -- --- PROOF ---
  unfold LinearARX.reachFloat
  split_ifs with hk
  · -- a given output
    convert Zonotope.project_outer _ (fun b : Fin q => finProdFinEquiv ((⟨k, hk⟩ : Fin p), b))
      ⟨_, h₀, rfl⟩ using 1
    funext b
    simp [LinearARX.stack]
  -- 1. the run of the centers
  let w := LinearARX.step_centerInput U u
  let z := sys.simulate (toRealVec Y₀.c) fun j => toRealVec (w j)
  have hz : ∀ k, p ≤ k → z k = ∑ i : Fin p, toRealMat (sys.Abar i) *ᵥ z (k - (i + 1))
      + ∑ j : Fin (p + 1), toRealMat (sys.Bbar j) *ᵥ toRealVec (w (k - j)) := fun k hk => by
    show sys.simulate _ _ k = _
    rw [LinearARX.simulate, dif_neg (not_lt.mpr hk)]
    rfl
  have hz₀ : LinearARX.stack p z 0 = toRealVec Y₀.c := sys.stack_simulate_zero _ _
  have hs := sys.mem_simulateFloat Y₀.c w (y := z) (fun k b => by
    have := congrFun hz₀ (finProdFinEquiv (k, b))
    simpa [LinearARX.stack, toRealVec] using this) hz k
  -- 2. both runs by the maps of the time point
  obtain ⟨C, D, hC, hD, hM⟩ := sys.generalOutputFloat_outer (K := k + 1) (k := k) (by
    rw [LinearARX.length_generalOutputFloat]; exact Nat.lt_succ_self k)
  have hdiff : y k = z k + C *ᵥ (LinearARX.stack p y 0 - toRealVec Y₀.c)
      + ((List.range (k + 1)).map fun j => D j *ᵥ (toRealVec (u j) + (v j - toRealVec (u j))
        - toRealVec (w j))).sum := by
    have e1 := hM y v hy
    have e2 := hM z (fun j => toRealVec (w j)) hz
    rw [hz₀] at e2
    have e3 : ((List.range (k + 1)).map fun j => D j *ᵥ (toRealVec (u j) + (v j - toRealVec (u j))
        - toRealVec (w j))).sum = ∑ j ∈ Finset.range (k + 1), D j *ᵥ v j
          - ∑ j ∈ Finset.range (k + 1), D j *ᵥ toRealVec (w j) := by
      rw [← Finset.sum_sub_distrib]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => mulVec_sub (D j) (v j) _)
      simp only [add_sub_cancel]
      rfl
    rw [e3, mulVec_sub, e1, e2]
    abel
  -- 3. each part in its set
  rw [hdiff]
  refine aux_foldl_mem hD (fun j => aux_deviation_mem (hv j)) _ ?_
  rw [Zonotope.materialise_eq]
  exact aux_add_mem (Zonotope.mem_pointIn _ hs)
    (Zonotope.mtimesIntervalMatStored_outer _ _ hC (Zonotope.sub_center_mem_recenter h₀))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
