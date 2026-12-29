module

public import CORALean.ContDynamics.NonlinDASys.Operations.NewtonTestTrees
public import CORALean.ContDynamics.NonlinDASys.Theorems.NewtonTestFloatSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses

@[expose] public section

/-!
# A passed Newton test of a tree system certifies a unique zero

The model of the trees encloses their value and its slopes on the boxes that its check accepts
(`NonlinearSys.dynModelFloat_encloses`), which are the two that `NonlinDASys.newtonTestFloat_sound`
asks for. The candidate `c` is free, whoever proposed it.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component, over the variables and the input
* `u₀` – value at which the input is held
* `c` – center of the box
* `r` – radius of the box
* `hint` – approximate inverse of the Jacobian at the center, if known

## Hypotheses
* `h` – the test passes

## Conclusion
* exactly one point within `r` of `c`, in the sup norm, is a zero of every tree at the input `u₀`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {k m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinDASys.newtonTestTrees_root {p : ℕ} {f : Fin k → DynExpr 𝕋} {u₀ : Vec 𝕋 m}
    {c : Vec 𝕋 k} {r : 𝕋} {hint : Option (Mat 𝕋 k k)}
    (h : NonlinDASys.newtonTestTrees p f u₀ c r hint = true) : -- --- CONCL ---
    ∃! z, z ∈ Metric.closedBall (toRealVec c) (toReal r) ∧
      ∀ i, (f i).eval z (toRealVec u₀) = 0 := by -- --- PROOF ---
  -- the system of the trees, enclosed by the model on the boxes it accepts
  have hM := NonlinearSys.dynModelFloat_encloses (m := m) (p := p) (f := f)
    (sys := { f := fun x u i => (f i).eval x u, q := 0, g := fun _ _ => 0 }) fun _ _ => rfl
  unfold NonlinDASys.newtonTestTrees at h
  generalize NonlinearSys.dynModelFloat p k m f = M at h hM
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hc, hB⟩, ht⟩ := h
  have hu : toRealVec u₀ ∈ (Interval.point u₀).toSet := Interval.mem_point u₀
  obtain ⟨z, ⟨hz, h0⟩, huniq⟩ := NonlinDASys.newtonTestFloat_sound
    (fun x i => (f i).eval x (toRealVec u₀)) _ _ c r
    (hM.toEncloses.f_mem _ _ hc _ (Interval.mem_point c) _ hu) (fun a ha a' ha' => by
      -- at a fixed input the slope is that of the variables
      obtain ⟨J, hJ, _, -, h⟩ := hM.toEncloses.slope_mem _ _ hB a ha a' ha' _ hu _ hu
      exact ⟨J, hJ, by simpa using h⟩) ht
  exact ⟨z, ⟨hz, fun i => congrFun h0 i⟩, fun w hw => huniq w ⟨hw.1, funext hw.2⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
