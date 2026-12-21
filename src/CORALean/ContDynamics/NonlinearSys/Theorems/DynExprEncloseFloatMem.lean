module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MinusOuter
public import CORALean.ContSet.Interval.Float.Theorems.UminusExact
public import CORALean.ContSet.Interval.Float.Theorems.SinOuter
public import CORALean.ContSet.Interval.Float.Theorems.CosOuter
public import CORALean.ContSet.Interval.Float.Theorems.PowerOuter
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsSmooth

@[expose] public section

/-!
# The oracle's range of a dynamics tree holds its real value

For a tree of the proved fragment (`DynExpr.IsSmooth`), a state in the box `X` and an input in
the box `U`, the tree's real value lies in its range `encloseFloat`: by induction on the tree,
each node's interval operation enclosing its real operation over its operands' boxes
(`plus_outer`, `minus_outer`, `times_outer`, `uminus_exact`, `sin_outer`, `cos_outer`,
`power_outer`; exp the scalar's own, exact, and monotone).

## Inputs
* `e` – the tree
* `p` – the tuning of the elementary functions
* `X` – the box of the states
* `U` – the box of the inputs
* `x` – the state, a point of `X`
* `u` – the input, a point of `U`

## Hypotheses
* `he` – the tree lies in the fragment
* `hx` – the state lies in its box
* `hu` – the input lies in its box

## Conclusion
* the tree's value lies in its range
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The scalar's own exp encloses `exp` on every box, with no bound on its ends. -/
private theorem aux_exp_mem {e : ElemOverride 𝕋} (he : elemOverride (𝕋 := 𝕋) = some e) (p : ℕ)
    {I : Interval (Vec 𝕋 1)} {y : ℝ} (hy : (fun _ => y : Vec ℝ 1) ∈ I.toSet) : -- --- CONCL ---
    (fun _ => Real.exp y : Vec ℝ 1) ∈ (I.exp p).toSet := by -- --- PROOF ---
  intro i
  have h := (elemOverride_std e he).2.2.1
  have hi : toReal (I.inf i) ≤ y ∧ y ≤ toReal (I.sup i) := hy i
  show toReal (expDown p (I.inf i)) ≤ Real.exp y ∧ Real.exp y ≤ toReal (expUp p (I.sup i))
  unfold expDown expUp
  rw [he]
  exact ⟨(h _).le.trans (Real.exp_le_exp.2 hi.1), (Real.exp_le_exp.2 hi.2).trans (h _).ge⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.encloseFloat_mem {e : DynExpr 𝕋} (he : e.IsSmooth n m) (p : ℕ)
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)} {x : Vec ℝ n} {u : Vec ℝ m}
    (hx : x ∈ X.toSet) (hu : u ∈ U.toSet) : -- --- CONCL ---
    (fun _ => e.eval x u : Vec ℝ 1) ∈ (e.encloseFloat p X U).toSet := by -- --- PROOF ---
  induction e with
  -- 1. a constant is its own point box, a variable its coordinate of the box
  | zero =>
    intro _
    show toReal (FloatOps.zero : 𝕋) ≤ 0 ∧ (0 : ℝ) ≤ toReal (FloatOps.zero : 𝕋)
    rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩
  | one =>
    intro _
    show toReal (FloatOps.one : 𝕋) ≤ 1 ∧ (1 : ℝ) ≤ toReal (FloatOps.one : 𝕋)
    rw [toReal_one]; exact ⟨le_rfl, le_rfl⟩
  | const c => exact fun _ => ⟨le_rfl, le_rfl⟩
  | x i =>
    have hi : i < n := he
    simp only [DynExpr.eval, DynExpr.encloseFloat, dif_pos hi]
    exact fun _ => hx ⟨i, hi⟩
  | u j =>
    have hj : j < m := he
    simp only [DynExpr.eval, DynExpr.encloseFloat, dif_pos hj]
    exact fun _ => hu ⟨j, hj⟩
  -- 2. each interval operation encloses its real operation over its operands' boxes
  | add a b iha ihb =>
    exact Interval.plus_outer _ _ ⟨_, iha he.1, _, ihb he.2, rfl⟩
  | sub a b iha ihb =>
    exact Interval.minus_outer _ _ ⟨_, iha he.1, _, ihb he.2, rfl⟩
  | mul a b iha ihb =>
    exact Interval.times_outer _ _ ⟨_, iha he.1, _, ihb he.2, rfl⟩
  -- the negation is exact, so its box is the negated operand box
  | neg a iha =>
    show _ ∈ (Interval.uminus _).toSet
    rw [← Interval.uminus_exact]
    rw [Set.mem_neg]
    convert iha he using 1
    funext i
    simp [DynExpr.eval]
  | sin a iha => exact Interval.sin_outer p _ ⟨_, iha he, rfl⟩
  | cos a iha => exact Interval.cos_outer p _ ⟨_, iha he, rfl⟩
  | exp a iha =>
    obtain ⟨hs, ha⟩ := he
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hs
    exact aux_exp_mem hE p (iha ha)
  | pow a k iha =>
    obtain ⟨hk, -, ha⟩ := he
    simp only [DynExpr.eval, DynExpr.encloseFloat, if_pos hk]
    exact Interval.power_outer _ k.toNat ⟨_, iha ha, rfl⟩
  | div _ _ | sqrt _ | log _ | tan _ | atan _ => exact he.elim

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
