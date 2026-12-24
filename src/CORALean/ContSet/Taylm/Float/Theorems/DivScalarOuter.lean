module

public import CORALean.ContSet.Taylm.Float.Operations.DivScalar
public import CORALean.ContSet.Taylm.Float.Theorems.BoundsMonoMem
public import CORALean.ContSet.Taylm.Float.Theorems.ScaleOuter
public import CORALean.ContSet.Taylm.Float.Theorems.TimesZeroInfMem

@[expose] public section

/-!
# A Taylor model divided by a number: outer enclosure

The upper end of the reciprocal scales the model (`Taylm.scale_outer`); the rest is a number
between `inf - sup` and `0` times the function.

## Inputs
* `T` – Taylor model
* `f` – function `T` encloses
* `s` – divisor

## Hypotheses
* `h` – `T` encloses `f`

## Conclusion
* every model returned encloses the quotient
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.divScalar_outer {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f)
    (s : 𝕋) : -- --- CONCL ---
    ∀ S ∈ T.divScalar s, S.Encloses fun t => f t / toReal s := by -- --- PROOF ---
  intro S hS
  obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hS
  -- the reciprocal lies in `I`
  have hr : toReal I.inf ≤ 1 / toReal s ∧ 1 / toReal s ≤ toReal I.sup := by
    split_ifs at hI with h1 h2 <;> obtain rfl := Option.some.inj hI
    · have h1 := toReal_lt_of_ltStrict h1
      rw [toReal_zero] at h1
      have a := divDown_le_div one s h1
      have b := div_le_divUp one s h1
      rw [toReal_one] at a b
      exact ⟨a, b⟩
    · have h2 := toReal_lt_of_ltStrict h2
      rw [toReal_zero] at h2
      have hn : 0 < toReal (neg s) := by rw [toReal_neg]; linarith
      have a := divDown_le_div one (neg s) hn
      have b := div_le_divUp one (neg s) hn
      rw [toReal_one, toReal_neg, one_div_neg_eq_neg_one_div] at a b
      simp only [toReal_neg]
      constructor <;> linarith
  intro t ht
  have hw := subDown_le_sub I.inf I.sup
  -- the scaled model, and the rest in the remainder
  have hs := Taylm.scale_outer h I.sup t ht
  have hb := Taylm.boundsMono_mem h ht
  have hm := Taylm.timesZeroInf_mem (a := ⟨subDown I.inf I.sup, zero⟩) (b := T.boundsMono)
    (x := 1 / toReal s - toReal I.sup) (y := f t) (by dsimp only; linarith [hr.1])
    (by dsimp only; rw [toReal_zero]; linarith [hr.2]) hb.1 hb.2
  have e : f t / toReal s = f t * toReal I.sup + (1 / toReal s - toReal I.sup) * f t := by ring
  have := addDown_le_add (T.scale I.sup).rem.inf
    (Taylm.timesZeroInf ⟨subDown I.inf I.sup, zero⟩ T.boundsMono).inf
  have := add_le_addUp (T.scale I.sup).rem.sup
    (Taylm.timesZeroInf ⟨subDown I.inf I.sup, zero⟩ T.boundsMono).sup
  beta_reduce
  rw [e]
  simp only [Taylm.widened, Taylm.inflated, Real.Taylm.poly] at *
  constructor <;> linarith [hs.1, hs.2, hm.1, hm.2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
