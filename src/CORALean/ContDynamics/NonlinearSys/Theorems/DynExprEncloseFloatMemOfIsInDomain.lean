module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MinusOuter
public import CORALean.ContSet.Interval.Float.Theorems.UminusExact
public import CORALean.ContSet.Interval.Float.Theorems.SinOuter
public import CORALean.ContSet.Interval.Float.Theorems.CosOuter
public import CORALean.ContSet.Interval.Float.Theorems.PowerOuter
public import CORALean.ContSet.Interval.Float.Theorems.RdivideOuter
public import CORALean.ContSet.Interval.Float.Theorems.SqrtOuter
public import CORALean.ContSet.Interval.Float.Theorems.AtanOuter
public import CORALean.ContSet.Interval.Float.Theorems.TanOuter
public import CORALean.ContSet.Interval.Float.Theorems.ExpOuter
public import CORALean.Global.Float.LogDownPosLe
public import CORALean.Global.Float.Log

@[expose] public section

/-!
# `DynExpr.encloseFloat` encloses the value of every tree within its domain

The value half of `encloseFloat_mem`, for the functions `DynExpr.IsSmooth` excludes: within
`DynExpr.IsInDomain` the box of a tree holds its value, so also the box of any derivative tree
`DynExpr.diff` builds that is within its domain. That the derivative tree is the derivative, and
that a reach run stays within the domain, this theorem does not say.

## Inputs
* `e` – tree
* `p` – tuning of the interval functions
* `X` – state box
* `U` – input box
* `x` – state in the state box
* `u` – input in the input box

## Hypotheses
* `he` – every operation of `e` is within its domain on the boxes
* `hx` – `x` lies in `X`
* `hu` – `u` lies in `U`

## Conclusion
* the tree's value lies in its box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.encloseFloat_mem_of_isInDomain {e : DynExpr 𝕋} {p : ℕ}
    {X : Float.Interval (Vec 𝕋 n)} {U : Float.Interval (Vec 𝕋 m)} (he : e.IsInDomain p X U)
    {x : Vec ℝ n} {u : Vec ℝ m} (hx : x ∈ X.toSet) (hu : u ∈ U.toSet) : -- --- CONCL ---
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
  -- an index out of range reads as zero on both sides
  | x i =>
    by_cases hi : i < n
    · simp only [DynExpr.eval, DynExpr.encloseFloat, dif_pos hi]
      exact fun _ => hx ⟨i, hi⟩
    · simp only [DynExpr.eval, DynExpr.encloseFloat, dif_neg hi]
      intro _
      show toReal (FloatOps.zero : 𝕋) ≤ 0 ∧ (0 : ℝ) ≤ toReal (FloatOps.zero : 𝕋)
      rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩
  | u j =>
    by_cases hj : j < m
    · simp only [DynExpr.eval, DynExpr.encloseFloat, dif_pos hj]
      exact fun _ => hu ⟨j, hj⟩
    · simp only [DynExpr.eval, DynExpr.encloseFloat, dif_neg hj]
      intro _
      show toReal (FloatOps.zero : 𝕋) ≤ 0 ∧ (0 : ℝ) ≤ toReal (FloatOps.zero : 𝕋)
      rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩
  -- 2. each interval operation encloses its real operation over its operands' boxes
  | add a b iha ihb => exact Interval.plus_outer _ _ ⟨_, iha he.1, _, ihb he.2, rfl⟩
  | sub a b iha ihb => exact Interval.minus_outer _ _ ⟨_, iha he.1, _, ihb he.2, rfl⟩
  | mul a b iha ihb => exact Interval.times_outer _ _ ⟨_, iha he.1, _, ihb he.2, rfl⟩
  | neg a iha =>
    show _ ∈ (Interval.uminus _).toSet
    rw [← Interval.uminus_exact]
    rw [Set.mem_neg]
    convert iha he using 1
    funext i
    simp [DynExpr.eval]
  -- the total functions, each by its interval theorem
  | sin a iha => exact Interval.sin_outer p _ ⟨_, iha he, rfl⟩
  | cos a iha => exact Interval.cos_outer p _ ⟨_, iha he, rfl⟩
  | sqrt a iha => exact Interval.sqrt_outer p _ ⟨_, iha he, rfl⟩
  | atan a iha => exact Interval.atan_outer p p _ ⟨_, iha he, rfl⟩
  -- the scalar's own exponential, with no bound on the ends
  | exp a iha =>
    obtain ⟨hs, ha⟩ := he
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hs
    intro i
    have h := (elemOverride_std E hE).2.2.1
    have hi := iha ha i
    show toReal (expDown p _) ≤ Real.exp _ ∧ Real.exp _ ≤ toReal (expUp p _)
    unfold expDown expUp
    rw [hE]
    exact ⟨(h _).le.trans (Real.exp_le_exp.2 hi.1), (Real.exp_le_exp.2 hi.2).trans (h _).ge⟩
  -- 3. the partial functions, on their certified domains
  | div a b iha ihb =>
    exact Interval.rdivide_outer _ _ he.2.2 ⟨_, iha he.1, _, ihb he.2.1, rfl⟩
  -- both ends by the monotone logarithm of a positive end
  | log a iha =>
    intro i
    have hi := iha he.1 i
    have hi0 : i = 0 := Subsingleton.elim _ _
    have hlo : 0 < toReal ((a.encloseFloat p X U).inf i) := hi0 ▸ he.2
    have hpos : 0 < a.eval x u := lt_of_lt_of_le hlo hi.1
    have hup : 0 < toReal ((a.encloseFloat p X U).sup i) := lt_of_lt_of_le hpos hi.2
    exact ⟨(logDownPos_le p p _ hlo).trans (Real.log_le_log hlo hi.1),
      (Real.log_le_log hpos hi.2).trans (le_logUp p p _ hup)⟩
  -- a certified range has both ends, which `tan_outer` bounds
  | tan a iha =>
    obtain ⟨ha, h1, h2⟩ := he
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h2
    have h := Interval.tan_outer p _ ⟨_, iha ha, rfl⟩
    intro i
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    show toReal (((Float.Interval.tan p (a.encloseFloat p X U)).lo 0).getD _)
        ≤ Real.tan (a.eval x u)
      ∧ Real.tan (a.eval x u) ≤ toReal (((Float.Interval.tan p (a.encloseFloat p X U)).hi 0).getD _)
    rw [hl, hw]
    exact ⟨(h 0).1 l hl, (h 0).2 w hw⟩
  -- a negative exponent is the quotient of one by the power
  | pow a k iha =>
    obtain ⟨ha, hk⟩ := he
    simp only [DynExpr.eval, DynExpr.encloseFloat]
    split
    · rename_i h0
      exact Interval.power_outer _ k.toNat ⟨_, iha ha, rfl⟩
    · rename_i h0
      have hnz := hk.resolve_left h0
      have hone : (fun _ => (1 : ℝ) : Vec ℝ 1)
          ∈ (Float.Interval.point fun _ : Fin 1 => (FloatOps.one : 𝕋)).toSet := fun _ => by
        show toReal (FloatOps.one : 𝕋) ≤ 1 ∧ (1 : ℝ) ≤ toReal (FloatOps.one : 𝕋)
        rw [toReal_one]; exact ⟨le_rfl, le_rfl⟩
      have h := Interval.rdivide_outer _ _ hnz
        ⟨_, hone, _, Interval.power_outer _ (-k).toNat ⟨_, iha ha, rfl⟩, rfl⟩
      convert h using 1
      funext i
      simp [one_div]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
