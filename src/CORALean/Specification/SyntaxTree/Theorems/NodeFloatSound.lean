module

public import CORALean.Specification.SyntaxTree.Operations.NodeFloat
public import CORALean.Specification.SyntaxTree.Theorems.PiFloatContains
public import CORALean.Specification.SyntaxTree.Theorems.SoundAcosFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundAcoshFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundAsinFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundAsinhFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundAtanFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundAtanhFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundCosFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundCoshFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundExpFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundLogFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundPowerFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundSinFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundSinhFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundSqrtFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundTanFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundTanhFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundUminusFloat

@[expose] public section

/-!
# A certified node is sound

Where `SyntaxTree.nodeFloat` returns a node over a sound tree, the node is sound and stands for the
function of its operator: the exact comparisons are the hypotheses of
`SyntaxTree.isSound_sinhFloat` and its siblings.

## Inputs
* `p` – tuning of the elementary functions
* `k` – tuning of `π` and of the Newton steps
* `steps` – Newton steps of the roots
* `op` – operator
* `t` – tree of the operand

## Hypotheses
* `h` – sound tree of the operand

## Conclusion
* sound node of the operator
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ} {B : Float.Interval
    (Vec 𝕋 n)}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SyntaxTree.nodeFloat_sound {p k steps : ℕ} (op : SyntaxTree.Unary)
    {t : Float.SyntaxTree 𝕋 n} (h : SyntaxTree.IsSoundFloat B t) : -- --- CONCL ---
    ∀ r ∈ SyntaxTree.nodeFloat p k steps op t,
      SyntaxTree.IsSoundFloat B r ∧ ∀ x, r.eval x = op.fn (t.eval x) := by -- --- PROOF ---
  intro r hr
  have R : ∀ a : 𝕋, ((ToRat.toRat a : ℚ) : ℝ) = toReal a := ToRat.toReal_toRat
  have M : (((2 : ℚ) ^ p / 2 : ℚ) : ℝ) = 2 ^ p / 2 := by push_cast; ring
  have L : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have L' : ∀ {a b : ℚ}, a < b → (a : ℝ) < b := fun h => by exact_mod_cast h
  have P : ∀ {a b : 𝕋}, ltStrict a b = true → toReal a < toReal b := fun h =>
      toReal_lt_of_ltStrict h
  -- one theorem per operator, its hypotheses read off the exact comparisons
  cases op <;> simp only [SyntaxTree.nodeFloat, Option.mem_def, Option.some.injEq,
    Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  case power m => subst hr; exact ⟨SyntaxTree.isSound_powerFloat steps m h, fun x => rfl⟩
  case uminus => subst hr; exact ⟨SyntaxTree.isSound_uminusFloat h, fun x => rfl⟩
  case sin => subst hr; exact ⟨SyntaxTree.isSound_sinFloat p k h, fun x => rfl⟩
  case cos => subst hr; exact ⟨SyntaxTree.isSound_cosFloat p k h, fun x => rfl⟩
  case atan => subst hr; exact ⟨SyntaxTree.isSound_atanFloat p k h, fun x => rfl⟩
  case sqrt =>
    obtain ⟨h1, rfl⟩ := hr
    refine ⟨SyntaxTree.isSound_sqrtFloat p h ?_, fun x => rfl⟩
    simpa [R] using L h1
  case exp =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_expFloat p k h (by simpa [R, M] using L h1)
      (by have := L h2; rw [R, M] at this; exact this), fun x => rfl⟩
  -- the logarithm and the inverse sines
  case log =>
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_logFloat p k h ⟨by simpa [R] using L h1, by simpa [R, M] using L h2⟩
      (by have := L h3; rw [R, M] at this; exact this), fun x => rfl⟩
  case asin =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_asinFloat p k h (by have := L h1; push_cast at this; rwa [R] at this)
      (by have := L h2; push_cast at this; rwa [R] at this), fun x => rfl⟩
  case acos =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_acosFloat p k h (by have := L h1; push_cast at this; rwa [R] at this)
      (by have := L h2; push_cast at this; rwa [R] at this), fun x => rfl⟩
  -- the hyperbolic functions
  case sinh =>
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_sinhFloat p k h
      ⟨by have := L h1; push_cast at this; rwa [R] at this,
        by have := L h2; push_cast at this; rwa [R] at this⟩
      (by have := L h3; push_cast at this; rw [R] at this; exact this), fun x => rfl⟩
  -- the range of the result is bounded too
  case cosh =>
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_coshFloat p k h
      ⟨by have := L h1; push_cast at this; rwa [R] at this,
        by have := L h2; push_cast at this; rwa [R] at this⟩
      (by have := L h3; push_cast at this; rw [R] at this; exact this), fun x => rfl⟩
  case tanh =>
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_tanhFloat p k h (by have := L h1; push_cast at this; rwa [R] at this)
      ⟨by have := L' h2; push_cast at this; rw [R] at this; exact this,
        by have := L h3; push_cast at this; rw [R] at this; exact this⟩, fun x => rfl⟩
  -- the inverse hyperbolic functions
  case asinh =>
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hr
    refine ⟨SyntaxTree.isSound_asinhFloat p k h (fun h0 => ?_)
      ⟨by have := L h2; push_cast at this; rw [R] at this; exact this,
        by have := L h3; push_cast at this; rw [R] at this; exact this⟩, fun x => rfl⟩
    rcases h1 with h1 | h1
    · have := L' h1; push_cast at this; rw [R] at this; linarith
    · have := L h1; push_cast at this; rwa [R] at this
  -- the operand from `1` on
  case acosh =>
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hr
    exact ⟨SyntaxTree.isSound_acoshFloat p k h (by have := L h1; push_cast at this; rwa [R] at this)
      (by have := L h2; push_cast at this; rwa [R] at this)
      (by have := L h3; push_cast at this; rw [R] at this; exact this), fun x => rfl⟩
  -- the operand strictly inside the domain
  case atanh =>
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, rfl⟩ := hr
    refine ⟨SyntaxTree.isSound_atanhFloat p k h
      ⟨by have := L' h1; push_cast at this; rwa [R] at this,
        by have := L' h2; push_cast at this; rwa [R] at this, fun h0 => ?_⟩
      (by have := L' h4; push_cast at this; rwa [R] at this)
      (by have := L' h5; push_cast at this; rwa [R] at this)
      (by have := L h6; push_cast at this; rw [R] at this; exact this), fun x => rfl⟩
    rcases h3 with h3 | h3
    · have := L' h3; push_cast at this; rw [R] at this; linarith
    · have := L h3; push_cast at this; rwa [R] at this
  -- the principal branch
  case tan =>
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := hr
    have hπ := (SyntaxTree.piFloat_contains (𝕋 := 𝕋) p k).1
    have a1 := P h1
    have a2 := P h2
    have a3 := P h3
    have a4 := P h4
    rw [toReal_neg, toReal_half] at a1
    rw [toReal_half] at a2
    rw [toReal_zero] at a3 a4
    exact ⟨SyntaxTree.isSound_tanFloat p k h ⟨by linarith, by linarith⟩ ⟨a3, a4⟩, fun x => rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
