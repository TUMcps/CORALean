module

public import CORALean.NN.Theorems.FgsmAttackFloatOuter

@[expose] public section

/-!
# The float FGSM step encloses CORA's backpropagated step

`x + ε sign(g)`, `g` the gradient that CORA's rule computes from the stored derivatives
(`IntervalChain.backprop` at the single point), lies in `IntervalChain.fgsmAttack`. No
smoothness is asked, so ReLU chains, which `fgsmAttack_outer` leaves out, are covered.

## Inputs
* `n` – input width
* `m` – output width
* `c` – float interval chain
* `r` – real interval chain
* `X` – input box
* `x` – input point
* `t` – target
* `E` – step box
* `ε` – step
* `lossDerF` – enclosure of the loss derivative
* `lossDer` – loss derivative

## Hypotheses
* `hc` – the float chain stands for the real chain
* `hx` – the point lies in the box
* `hε` – the step lies in its box
* `hl` – `lossDerF` encloses the loss derivative

## Conclusion
* the real step lies in the float box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.fgsmAttack_backprop {n m : ℕ} {c : IntervalChain 𝕋 n m}
    {r : Real.IntervalChain n m} (hc : c.Encloses r) (X : Interval (Vec 𝕋 n))
    {x : Vec ℝ n} (hx : x ∈ X.toSet) (t : Vec 𝕋 m) (E : Interval 𝕋) {ε : ℝ}
    (hε : toReal E.inf ≤ ε ∧ ε ≤ toReal E.sup)
    (lossDerF : Interval (Vec 𝕋 m) → Interval (Vec 𝕋 m) → Interval (Vec 𝕋 m))
    {lossDer : Vec ℝ m → Vec ℝ m → Vec ℝ m}
    (hl : ∀ (T Y : Interval (Vec 𝕋 m)) (t' y' : Vec ℝ m), t' ∈ T.toSet → y' ∈ Y.toSet →
      lossDer t' y' ∈ (lossDerF T Y).toSet) : -- --- CONCL ---
    (fun i => x i + ε * Real.sign ((r.backprop (x, x) (lossDer (toRealVec t) (r.toChain.eval x),
        lossDer (toRealVec t) (r.toChain.eval x))).1 i))
      ∈ (c.fgsmAttack X t E lossDerF).toSet := by -- --- PROOF ---
  -- the output of the network lies in the forward box
  have hy := (IntervalChain.fwd_outer hc (X, X) (x, x) hx hx).1
  rw [IntervalChain.real_fwd_degenerate] at hy
  -- so does the gradient of the loss in the box of the backpropagation
  have hg' := hl (Interval.point t) _ (toRealVec t) _ (Interval.mem_point t) hy
  have hg := (IntervalChain.backprop_outer hc (X, X) (x, x) (_, _) (_, _) hx hx hg' hg').1
  have hsign := Interval.signCora_outer _ ⟨_, hg, rfl⟩
  have hstep : (fun i => ε * Real.sign ((r.backprop (x, x)
      (lossDer (toRealVec t) (r.toChain.eval x),
        lossDer (toRealVec t) (r.toChain.eval x))).1 i)) ∈
      (Interval.times (⟨fun _ => E.inf, fun _ => E.sup⟩ : Interval (Vec 𝕋 n))
        (c.backpropAt X (lossDerF (Interval.point t) (c.fwd (X, X)).1)).signCora).toSet :=
    Interval.times_outer _ _ ⟨fun _ => ε, fun _ => hε, _, hsign, rfl⟩
  exact Interval.plus_outer _ _ (Set.add_mem_add hx hstep)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
