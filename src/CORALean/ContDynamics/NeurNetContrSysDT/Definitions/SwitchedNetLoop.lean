module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.ControlNet

@[expose] public section

/-!
# A discrete-time loop whose controller is chosen by an advisory

The vertical collision avoidance benchmark (VCAS) of ARCH-COMP: `K` networks, the one of the current
advisory scoring the `K` advisories. A next advisory has a largest score, whichever rule breaks a
tie, and the state steps by `x⁺ = A x + a d + b`. The actuation `a` is that of the next advisory, or
`0` where the advisory stays and the coordinate `watch` of the state already complies with it.

## Inputs
* `L` – the loop
* `s` – state and advisory before the step
* `s'` – state and advisory after it

## Conclusion
* `L.IsStep s s'` – the loop may go from `s` to `s'`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix


-- ========================================  MAIN TYPE  ========================================= --

/-- The networks, the step `A x + a d + b`, the actuation of each advisory and the bounds between
which `watch` complies with it: none for an advisory nothing complies with, or an open side. -/
structure SwitchedNetLoop (𝕋 : Type) [FloatOps 𝕋] (n K : ℕ) where
  /-- The network of each advisory. -/
  net : Fin K → ControlNet 𝕋 n K
  /-- The state matrix. -/
  A : Mat 𝕋 n n
  /-- The direction of the actuation. -/
  d : Vec 𝕋 n
  /-- The drift. -/
  b : Vec 𝕋 n
  /-- The actuation of each advisory. -/
  act : Fin K → 𝕋
  /-- The bounds of the complying values. -/
  comply : Fin K → Option (Option 𝕋 × Option 𝕋)
  /-- The coordinate the bounds are for. -/
  watch : Fin n

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n K : ℕ}

/-- Whether the value `v` complies with the advisory `j`. -/
def SwitchedNetLoop.Complies (L : SwitchedNetLoop 𝕋 n K) (j : Fin K) (v : ℝ) : Prop :=
  ∃ I ∈ L.comply j, (∀ lo ∈ I.1, toReal lo ≤ v) ∧ ∀ hi ∈ I.2, v ≤ toReal hi

open Classical in
/-- The actuation over ℝ at the step from the advisory `i` to `j`, the watched value being `v`. -/
noncomputable def SwitchedNetLoop.actuation (L : SwitchedNetLoop 𝕋 n K) (i j : Fin K) (v : ℝ) : ℝ :=
  if j = i ∧ L.Complies j v then 0 else toReal (L.act j)

/-- One step: the next advisory has a largest score, and the state moves under its actuation. -/
def SwitchedNetLoop.IsStep (L : SwitchedNetLoop 𝕋 n K) (s s' : Vec ℝ n × Fin K) : Prop :=
  (∀ i, (L.net s.2).eval s.1 i ≤ (L.net s.2).eval s.1 s'.2) ∧
    s'.1 = toRealMat L.A *ᵥ s.1 +
      (L.actuation s.2 s'.2 (s.1 L.watch) • toRealVec L.d + toRealVec L.b)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
