module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat

@[expose] public section

/-!
# `LinearSys.sampledDistanceFloat`

How far computed sampled matrices `S = [Ad Md]` lie from the exact ones,
`[e^{AΔt}, (∫₀^{Δt} e^{As} ds) M]`, the first rows of the exponential of `[A M; 0 0] Δt`: the
exponential is enclosed by `MatExp.expBallFloat` in the balancing scales of the augmented matrix,
and each entry's distance to `S` is bounded upwards. The same number bounds the distance of
`e^{AΔt}` from a given `Ad` when `A` was computed as its logarithm.

## Inputs
* `A` – system matrix
* `M` – the matrix of the constant terms (`n × q`, `q` may be `0`)
* `Δt` – time step
* `S` – the computed first rows

## Output
* the bound on every entry of the difference, `none` for a negative `Δt` or without an enclosure
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The augmented matrix `[A M; 0 0]`. -/
@[step_of LinearSys.sampledDistanceFloat]
def LinearSys.step_augmentedMatrixFloat (A : Mat 𝕋 n n) (M : Mat 𝕋 n q) : Mat 𝕋 (n + q) (n + q) :=
  fun i j => Fin.addCases (motive := fun _ => 𝕋)
    (fun i' => Fin.addCases (motive := fun _ => 𝕋) (A i') (M i') j) (fun _ => zero) i


-- =====================================  MAIN DEFINITION  ====================================== --

/-- An upper bound on every `|S - [e^{AΔt}, T M]|`. -/
def LinearSys.sampledDistanceFloat (A : Mat 𝕋 n n) (M : Mat 𝕋 n q) (Δt : 𝕋)
    (S : Mat 𝕋 n (n + q)) : Option 𝕋 :=
  let B := LinearSys.step_augmentedMatrixFloat A M                             -- [A M; 0 0]
  let s := (MatExp.balanceScalesFloat B).sup                                   -- its scales
  if !(le zero Δt && (List.finRange (n + q)).all fun k => ltStrict zero (s k)) then none else
  (MatExp.expBallFloat B s Δt).map fun p =>                  -- D, r: ‖S⁻¹(e^{BΔt} - D)S‖ ≤ r
    maximumOver fun i : Fin n => maximumOver fun k : Fin (n + q) =>
      let d := p.1 (Fin.castAdd q i) k
      addUp (maximum (subUp (S i k) d) (subUp d (S i k)))                      -- |S - D|
        (divUp (mulUp p.2 (s (Fin.castAdd q i))) (s k))                        -- + r sᵢ / sₖ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
