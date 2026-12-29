module

public import CORALean.Global.ExprAffineFloat
public import CORALean.Global.ExprEval
public import CORALean.Global.SpaceExSemantics
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The coefficients of an affine expression give its value

At `ℝ`, with exact elementary functions, an expression that `ExprData.affineFloat` splits has at
every point the value of its constant plus the sum of the coefficients times the variables. These
are the rows `A x + B u + c` of a linear system and `a x ≤ b` of a polytope that the SpaceEx
converter reads from a formula.

## Inputs
* `elem` – value of an elementary function
* `e` – expression
* `out` – coefficients and constant of `e`
* `env` – value of every variable

## Hypotheses
* `helem` – the elementary functions are the real ones
* `h` – the expression is split

## Conclusion
* the value of `e` is that of the split
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Adding a term adds its value. -/
private lemma aux_addTerm (i : ℕ) (s : ℝ) (env : ℕ → ℝ) (l : List (ℕ × ℝ)) : -- --- CONCL ---
    ((ExprData.addTerm i s l).map fun p => p.2 * env p.1).sum
      = (l.map fun p => p.2 * env p.1).sum + s * env i := by -- --- PROOF ---
  have h0 : addUp (zero : ℝ) s = s := zero_add s
  induction l with
  | nil => simp [ExprData.addTerm, h0]
  | cons q rest ih =>
    obtain ⟨j, t⟩ := q
    simp only [ExprData.addTerm]
    split_ifs with h1 h2
    · simp [h0, add_comm]
    · subst h2
      have h3 : addUp t s = t + s := rfl
      simp only [List.map_cons, List.sum_cons, h3]
      ring
    · simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- A number has its value at every point. -/
private lemma aux_number {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) (env : ℕ → ℝ) (e : ExprData ℝ) (x : ℝ)
    (h : e.numberFloat elem = .ok (some x)) : -- --- CONCL ---
    e.eval env = x := by -- --- PROOF ---
  induction e generalizing x with
  | const v => cases h; rfl
  | var i => cases h
  -- a power of numbers is refused
  | pow a n _ | rpow a p _ =>
    simp only [ExprData.numberFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h <;> cases h
  -- the functions of one operand keep the value of their operand
  | neg a ih =>
    simp only [ExprData.numberFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i y hy
        cases h
        simp only [ExprData.eval, ih y hy]
        rfl
      · cases h
  -- an elementary function of a number
  | fn f a ih =>
    simp only [ExprData.numberFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i y hy
        split at h
        · cases h
        · rename_i z hz
          simp only [ExprData.eval, ih y hy, ← helem f y z hz]
          exact Option.some.inj (Except.ok.inj h)
      · cases h
  -- the operations of two operands
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    simp only [ExprData.numberFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i y hy
        split at h
        · cases h
        · split at h
          · rename_i z hz
            cases h
            simp only [ExprData.eval, iha y hy, ihb z hz]
            rfl
          · cases h
      · cases h

/-- Adding a number as a whole adds its value. -/
private lemma aux_addNumber {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) (env : ℕ → ℝ) (e : ExprData ℝ) (scale : ℝ)
    (out out' : ExprData.Split ℝ) (h : ExprData.addNumber elem e scale out = .ok (some out'))
    : -- --- CONCL ---
    out'.value env = out.value env + scale * e.eval env := by -- --- PROOF ---
  simp only [ExprData.addNumber, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · rename_i x hx
      cases h
      rw [aux_number helem env e x hx]
      change out.2 + scale * x + _ = out.2 + _ + scale * x
      ring
    · cases h

/-- Adding a scaled expression adds its value. -/
private lemma aux_addAffine {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) (env : ℕ → ℝ) (e : ExprData ℝ)
    : -- --- CONCL ---
    ∀ (scale : ℝ) (out out' : ExprData.Split ℝ),
      e.addAffineFloat elem scale out = .ok (some out') →
        out'.value env = out.value env + scale * e.eval env := by -- --- PROOF ---
  induction e with
  -- numbers as a whole
  | const v => exact fun s o o' h => aux_addNumber helem env _ s o o' h
  | pow a n _ => exact fun s o o' h => aux_addNumber helem env _ s o o' h
  | rpow a p _ => exact fun s o o' h => aux_addNumber helem env _ s o o' h
  | fn f a _ => exact fun s o o' h => aux_addNumber helem env _ s o o' h
  -- a variable adds its term
  | var i =>
    intro s o o' h
    cases h
    change o.2 + _ = o.2 + _ + s * env i
    rw [aux_addTerm]
    ring
  -- a sum adds both operands
  | add a b iha ihb =>
    intro s o o' h
    simp only [ExprData.addAffineFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i m hm
        rw [ihb _ _ _ h, iha _ _ _ hm]
        simp only [ExprData.eval]
        ring
      · cases h
  -- a difference negates the scale of the second
  | sub a b iha ihb =>
    intro s o o' h
    simp only [ExprData.addAffineFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i m hm
        rw [ihb _ _ _ h, iha _ _ _ hm, show FloatOps.neg s = -s from rfl]
        simp only [ExprData.eval]
        ring
      · cases h
  | neg a iha =>
    intro s o o' h
    rw [iha _ _ _ h, show FloatOps.neg s = -s from rfl]
    simp only [ExprData.eval]
    ring
  -- a product with a number scales the other factor
  | mul a b iha ihb =>
    intro s o o' h
    simp only [ExprData.addAffineFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i x hx
        rw [ihb _ _ _ h, show mulUp s x = s * x from rfl]
        simp only [ExprData.eval, aux_number helem env a x hx]
        ring
      · split at h
        · cases h
        · split at h
          · rename_i y hy
            rw [iha _ _ _ h, show mulUp s y = s * y from rfl]
            simp only [ExprData.eval, aux_number helem env b y hy]
            ring
          · cases h
  -- a quotient by a number divides the scale
  | div a b iha _ =>
    intro s o o' h
    simp only [ExprData.addAffineFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i y hy
        rw [iha _ _ _ h, show divUp s y = s / y from rfl]
        simp only [ExprData.eval, aux_number helem env b y hy]
        ring
      · cases h

/-- Dropping the zero coefficients keeps the value. -/
private lemma aux_filter (env : ℕ → ℝ) (l : List (ℕ × ℝ)) : -- --- CONCL ---
    ((l.filter fun p => !(le p.2 zero && le zero p.2)).map fun p => p.2 * env p.1).sum
      = (l.map fun p => p.2 * env p.1).sum := by -- --- PROOF ---
  induction l with
  | nil => rfl
  | cons q rest ih =>
    rw [List.filter_cons]
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons, ih]
    · have h' : (le q.2 zero && le zero q.2) = true := by simpa using h
      rw [Bool.and_eq_true] at h'
      have h2 : q.2 = 0 := le_antisymm (SoundFloatArithmetic.toReal_le_of_le (𝕋 := ℝ) h'.1)
        (SoundFloatArithmetic.toReal_le_of_le (𝕋 := ℝ) h'.2)
      rw [List.map_cons, List.sum_cons, ih, h2]
      ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprData.affineFloat_eval {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) (e : ExprData ℝ)
    {out : ExprData.Split ℝ} (h : e.affineFloat elem = .ok (some out))
    (env : ℕ → ℝ) : -- --- CONCL ---
    e.eval env = out.value env := by -- --- PROOF ---
  simp only [ExprData.affineFloat, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · rename_i m hm
      cases h
      have hm' := aux_addAffine helem env e _ _ _ hm
      have h1 : (one : ℝ) = 1 := rfl
      have h0 : ExprData.Split.value ([], zero) env = 0 := by
        change (zero : ℝ) + 0 = 0
        rw [add_zero]
        rfl
      rw [h1, h0, zero_add, one_mul] at hm'
      rw [← hm']
      exact (congrArg (m.2 + ·) (aux_filter env m.1)).symm
    · cases h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
