module

public import CORALean.Global.ExprEval
public import CORALean.Global.ExprEvalFloat

@[expose] public section

/-!
# CORA.cpp's evaluation at a point is the expression's value in exact arithmetic

`ExprData.evalFloat` and `ExprData.evalMatrixFloat` round every operation once, to nearest in a
run that is CORA.cpp's. Where the scalar's operations are exact, what they return is
`ExprData.eval`: the order of the operations, the powers by repeated squaring and the shortcuts for
constants compute the expression and nothing else.

## Inputs
* `x` – values of the variables
* `e` – the expression

## Hypotheses
* `hadd` – the sum is exact
* `hmul` – the product is exact
* `hdiv` – the quotient is exact
* `hfn` – the elementary functions are exact
* `hsqrt` – the square root is exact

## Conclusion
* every value returned is the value of the expression
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic FloatOps ExprEvalFloat

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

-- the steps are opened here: `Global` has no `Theorems/` for the scope check's satellites
set_option linter.stepOf false

/-- Repeated squaring multiplies the result so far by `base ^ k`. -/
private lemma aux_go (hmul : ∀ a b : 𝕋, toReal (mulUp a b) = toReal a * toReal b)
    (fuel k : ℕ) (base : 𝕋) (r : Option 𝕋) (hk : k ≤ fuel) : -- --- CONCL ---
    toReal ((step_squareMultiply.go fuel k base r).getD one)
      = toReal (r.getD one) * toReal base ^ k := by -- --- PROOF ---
  induction fuel generalizing k base r with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [step_squareMultiply.go]
  | succ fuel ih =>
    rw [step_squareMultiply.go.eq_def]
    dsimp only
    split
    · next h => simp [h]
    next h =>
    -- the result so far takes `base` if the lowest bit is set
    have hr : toReal ((if k % 2 = 1 then some (match r with
          | some y => mulUp y base
          | none => base) else r).getD one)
        = toReal (r.getD one) * toReal base ^ (k % 2) := by
      split
      · next hodd =>
        cases r <;> simp [hodd, hmul, toReal_one]
      · next hodd =>
        rw [show k % 2 = 0 by omega, pow_zero, mul_one]
    -- the other bits are those of `k / 2` over the square
    refine (ih _ _ _ (by omega)).trans ((congrArg₂ (· * ·) hr rfl).trans ?_)
    split
    · next hk1 =>
      rw [hmul, ← pow_two, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]
    · next hk1 =>
      obtain rfl : k = 1 := by omega
      simp

/-- `exprPowerFloat` is the integer power. -/
private lemma aux_power (hmul : ∀ a b : 𝕋, toReal (mulUp a b) = toReal a * toReal b)
    (hdiv : ∀ a b : 𝕋, toReal (divUp a b) = toReal a / toReal b) (a : 𝕋) (n : ℤ) : -- --- CONCL ---
    toReal (exprPowerFloat a n) = toReal a ^ n := by -- --- PROOF ---
  have hpos : ∀ m : ℕ, toReal (step_squareMultiply a m) = toReal a ^ m := by
    intro m
    rw [step_squareMultiply, aux_go hmul _ _ _ _ le_rfl]
    simp [toReal_one]
  unfold exprPowerFloat
  split_ifs with hneg h0
  · rw [hdiv, hpos, toReal_one, one_div, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  · rw [h0, toReal_one, zpow_zero]
  · rw [hpos, ← zpow_natCast]
    congr 1
    omega


-- =======================================  MAIN THEOREM  ======================================= --

/-- In exact arithmetic `evalFloat` returns the value of the expression. -/
theorem ExprData.evalFloat_exact
    (hadd : ∀ a b : 𝕋, toReal (addUp a b) = toReal a + toReal b)
    (hmul : ∀ a b : 𝕋, toReal (mulUp a b) = toReal a * toReal b)
    (hdiv : ∀ a b : 𝕋, toReal (divUp a b) = toReal a / toReal b)
    (hfn : ∀ (f : ExprFn) (a v : 𝕋), step_fnValue f a = .ok v → toReal v = f.eval (toReal a))
    (hsqrt : ∀ r ∈ sqrtUpOverride (𝕋 := 𝕋), ∀ a, toReal (r 20 a) = √(toReal a))
    {x : Array 𝕋} (e : ExprData 𝕋) : -- --- CONCL ---
    ∀ v, e.evalFloat x = .ok v →
      toReal v = e.eval fun i => toReal (x.getD i zero) := by -- --- PROOF ---
  -- a `do` block that returns came from operands that return
  have hbind : ∀ (m : Except String 𝕋) (g : 𝕋 → Except String 𝕋) (v : 𝕋),
      (m >>= g) = .ok v → ∃ y, m = .ok y ∧ g y = .ok v := by
    intro m g v h
    cases m with
    | error msg => simp [bind, Except.bind] at h
    | ok y => exact ⟨y, rfl, h⟩
  have hok : ∀ {y v : 𝕋}, (pure y : Except String 𝕋) = .ok v → y = v := fun h => by
    simpa [pure, Except.pure] using h
  -- the cases of the evaluation: the leaves
  fun_induction ExprData.evalFloat x e with
  | case1 c => intro v h; obtain rfl := hok h; rfl
  | case2 i hi =>
    intro v h
    obtain rfl := hok h
    simp [ExprData.eval, Array.getD, hi]
  | case3 i hi => intro v h; cases h
  -- the shortcuts for a constant factor or divisor
  | case4 a c ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hmul, ih y hy]
    rfl
  | case5 c b _ ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hmul, ih y hy]
    exact mul_comm _ _
  -- a constant divisor: divided by if it is 0, else multiplied by its reciprocal
  | case6 a c _ ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hdiv, ih y hy]
    rfl
  | case7 a c _ ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hmul, hdiv, toReal_one, ih y hy, mul_one_div]
    rfl
  -- the sum, the difference, the product and the quotient
  | case8 a b iha ihb =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain ⟨z, hz, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hadd, iha y hy, ihb z hz]
    rfl
  | case9 a b iha ihb =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain ⟨z, hz, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hadd, toReal_neg, iha y hy, ihb z hz, ← sub_eq_add_neg]
    rfl
  -- the product and the quotient of two operands that are no constants
  | case10 a b _ _ iha ihb =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain ⟨z, hz, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hmul, iha y hy, ihb z hz]
    rfl
  | case11 a b _ iha ihb =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain ⟨z, hz, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hdiv, iha y hy, ihb z hz]
    rfl
  -- the negation and the powers
  | case12 a ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [hmul, toReal_neg, toReal_one, mul_neg_one, ih y hy]
    rfl
  | case13 a n ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    obtain rfl := hok h
    rw [aux_power hmul hdiv, ih y hy]
    rfl
  -- the real power: only the square root is served
  | case14 a p hp ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    have hhalf : toReal p = 1 / 2 := by
      rw [Bool.and_eq_true] at hp
      have h1 := toReal_le_of_le hp.1
      have h2 := toReal_le_of_le hp.2
      rw [toReal_half, toReal_one] at h1 h2
      exact le_antisymm h1 h2
    unfold step_sqrt at h
    split at h
    · next r hr =>
      obtain rfl := hok h
      rw [hsqrt r hr, ih y hy, Real.sqrt_eq_rpow, ← hhalf]
      rfl
    · cases h
  | case15 a p hp => intro v h; cases h
  -- the elementary functions, exact by hypothesis
  | case16 f a ih =>
    intro v h
    obtain ⟨y, hy, h⟩ := hbind _ _ _ h
    rw [hfn f y v h, ih y hy]
    rfl

/-- In exact arithmetic `evalMatrixFloat` returns the values of the `rows × cols` expressions from
`first` on, row by row. -/
theorem ExprData.evalMatrixFloat_exact
    (hadd : ∀ a b : 𝕋, toReal (addUp a b) = toReal a + toReal b)
    (hmul : ∀ a b : 𝕋, toReal (mulUp a b) = toReal a * toReal b)
    (hdiv : ∀ a b : 𝕋, toReal (divUp a b) = toReal a / toReal b)
    (hfn : ∀ (f : ExprFn) (a v : 𝕋), step_fnValue f a = .ok v → toReal v = f.eval (toReal a))
    (hsqrt : ∀ r ∈ sqrtUpOverride (𝕋 := 𝕋), ∀ a, toReal (r 20 a) = √(toReal a))
    {es : Array (ExprData 𝕋)} {first rows cols : ℕ} {x : Array 𝕋} : -- --- CONCL ---
    ∀ out, ExprData.evalMatrixFloat es first rows cols x = .ok out →
      List.Forall₂ (fun k v => toReal v
          = (es.getD (first + k) (.const zero)).eval fun i => toReal (x.getD i zero))
        (List.range (rows * cols)) out.toList := by -- --- PROOF ---
  intro out h
  -- the entries one by one
  have hlist : ∀ (f : ℕ → Except String 𝕋) (P : ℕ → 𝕋 → Prop), (∀ k v, f k = .ok v → P k v) →
      ∀ (ks : List ℕ) (vs : List 𝕋), ks.mapM f = .ok vs → List.Forall₂ P ks vs := by
    intro f P hf ks
    induction ks with
    | nil =>
      intro vs h
      obtain rfl : [] = vs := by simpa [pure, Except.pure] using h
      exact .nil
    | cons k ks ih =>
      intro vs h
      rw [List.mapM_cons] at h
      cases hk : f k with
      | error msg => simp [hk, bind, Except.bind] at h
      | ok v =>
        cases hks : ks.mapM f with
        | error msg => simp [hk, hks, bind, Except.bind] at h
        | ok ws =>
          obtain rfl : v :: ws = vs := by
            simpa [hk, hks, bind, Except.bind, pure, Except.pure] using h
          exact .cons (hf _ _ hk) (ih _ hks)
  -- the function that is mapped over the indices
  let f : ℕ → Except String 𝕋 := fun k =>
    let e := es.getD (first + k) (.const zero)
    if e.isZeroFloat then pure zero else e.evalFloat x
  have h' : List.toArray <$> (List.range (rows * cols)).mapM f = .ok out := by
    rw [← List.mapM_toArray]
    exact h
  refine hlist f _ (fun k v hk => ?_) (List.range (rows * cols)) out.toList ?_
  -- each entry is exact
  · -- an entry that is the constant 0 is 0 without an evaluation
    dsimp only [f] at hk
    split at hk
    · next hz =>
      obtain rfl : zero = v := by simpa [pure, Except.pure] using hk
      cases he : es.getD (first + k) (.const zero) with
      | const c =>
        rw [he, ExprData.isZeroFloat, Bool.and_eq_true] at hz
        have h1 := toReal_le_of_le hz.1
        have h2 := toReal_le_of_le hz.2
        rw [toReal_zero] at h1 h2 ⊢
        exact (le_antisymm h1 h2).symm ▸ rfl
      | _ => simp [he, ExprData.isZeroFloat] at hz
    · exact ExprData.evalFloat_exact hadd hmul hdiv hfn hsqrt _ v hk
  · cases hm : (List.range (rows * cols)).mapM f with
    | error msg => rw [hm] at h'; cases h'
    | ok vs => rw [hm] at h'; cases h'; rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
