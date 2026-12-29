module

public import CORALean.Global.ExprEval
public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.Global.ExprAffineFloat
public import CORALean.Global.SpaceExProduct

@[expose] public section

/-!
# What the conditions, sets and jumps of a SpaceEx model mean

The relation between two reals, the points at which a condition, a row of a polytope or a function
of a level set holds, the bounds of a variable and when a jump can be taken.

## Inputs
* `x` – left side of a relation
* `y` – right side

## Output
* the meaning of each object of the converter as a proposition
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- A relation between two reals. -/
def SpaceEx.Compare.Holds (x y : ℝ) : SpaceEx.Compare → Prop
  | .le => x ≤ y
  | .lt => x < y
  | .ge => x ≥ y
  | .gt => x > y
  | .eq => x = y
  | .always => True
  | .never => False

/-- The condition holds at the point. -/
def SpaceEx.Condition.Holds (env : ℕ → ℝ) (c : SpaceEx.Condition 𝕋) : Prop :=
  if c.equality then c.f.eval env = 0
  else if c.strict then c.f.eval env < 0 else c.f.eval env ≤ 0

/-- The condition holds at the point, a strict one read as `≤`. -/
def SpaceEx.Condition.HoldsClosed (env : ℕ → ℝ) (c : SpaceEx.Condition 𝕋) : Prop :=
  if c.equality then c.f.eval env = 0 else c.f.eval env ≤ 0

/-- The sum of the products of two lists. -/
def SpaceEx.dot (a x : List ℝ) : ℝ := (List.zipWith (· * ·) a x).sum

/-- The point meets the row. -/
def SpaceEx.Row.Holds (x : List ℝ) (r : SpaceEx.Row ℝ) : Prop :=
  if r.equality then SpaceEx.dot r.a x = r.b else SpaceEx.dot r.a x ≤ r.b

/-- A function of a level set holds at the point: `f = 0` for an equality, else `f ≤ 0`. -/
def SpaceEx.IsInLevel (env : ℕ → ℝ) (e : ExprData 𝕋 × Bool) : Prop :=
  if e.2 then e.1.eval env = 0 else e.1.eval env ≤ 0

/-- The value lies within the bounds; `none` is unbounded. -/
def SpaceEx.IsInBounds (b : Option ℝ × Option ℝ) (x : ℝ) : Prop :=
  (∀ l, b.1 = some l → l ≤ x) ∧ ∀ u, b.2 = some u → x ≤ u

/-- The condition is affine with at most one variable. -/
def SpaceEx.Condition.IsOnOneVariable (elem : ExprFn → ℝ → Except String ℝ)
    (c : SpaceEx.Condition ℝ) : Prop :=
  ∃ a k, c.f.affineFloat elem = .ok (some (a, k)) ∧ a.length ≤ 1

/-- Every variable of the list has in `d` the value of its expression at `env`. -/
def SpaceEx.Assigns (env d : ℕ → ℝ) (l : List (ℕ × ExprData 𝕋)) : Prop :=
  ∀ p ∈ l, d p.1 = p.2.eval env

/-- The jump can be taken from `env` to `env'`. -/
def SpaceEx.Jump.IsEnabled (env env' : ℕ → ℝ) (x : SpaceEx.Jump 𝕋) : Prop :=
  (∀ c ∈ x.guard, c.Holds env) ∧ SpaceEx.Assigns env env' x.reset
/-- The value of a split. -/
noncomputable def ExprData.Split.value (s : ExprData.Split ℝ) (env : ℕ → ℝ) : ℝ :=
  s.2 + (s.1.map fun p => p.2 * env p.1).sum


end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
