module

public import CORALean.NN.Layers.Operations.ClampUnit
public import CORALean.NN.Layers.Operations.ProductLine

@[expose] public section

/-!
# A plane of a product between its line and McCormick's planes

CORA.cpp's `priv_product_planes`, one row and one pair: `y = a b` is bounded below (`up = false`)
or above by the plane `(1 - g) Z + g (t P₁ + (1 - t) P₂)`, `Z = z_a a + z_b b + z_o` a plane that
holds on the operands (`productLine`'s), `P₁`, `P₂` McCormick's at `[l_a, u_a] × [l_b, u_b]`: below
`l_b a + l_a b - l_a l_b` and `u_b a + u_a b - u_a u_b`, above the same with `b`'s bounds crossed.
The mix `g` and the side `t` are clamped into `[0, 1]`. The offset moves outward by CORA.cpp's
margin `g size w` and by the gaps of the slopes' two roundings times the operands (zero at nearest,
where this is CORA.cpp's order).

## Inputs
* `w` – the margin's factor (CORA.cpp's `16 eps`)
* `up` – whether the plane is above `a b`
* `mix` – the part of McCormick's planes, clamped into `[0, 1]`
* `side` – the part of the first of them, clamped into `[0, 1]`
* `la` – lower bound of `a`
* `ua` – upper bound of `a`
* `lb` – lower bound of `b`
* `ub` – upper bound of `b`
* `za` – slope in `a` of the plane that holds
* `zb` – its slope in `b`
* `zo` – its offset

## Output
* the plane's slope in `a`, its slope in `b` and its offset
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `z + g (p₂ + t (p₁ - p₂) - z)`, rounded down. -/
@[step_of productPlane]
def step_blendDown (g t z p₁ p₂ : 𝕋) : 𝕋 :=
  addDown z (mulDown g (subDown (addDown p₂ (mulDown t (subDown p₁ p₂))) z))

/-- `z + g (p₂ + t (p₁ - p₂) - z)`, rounded up. -/
@[step_of productPlane]
def step_blendUp (g t z p₁ p₂ : 𝕋) : 𝕋 :=
  addUp z (mulUp g (subUp (addUp p₂ (mulUp t (subUp p₁ p₂))) z))

/-- The outward move of the offset's margin, `g ((|l_a| + |u_a|) (|l_b| + |u_b| + |z_a|) +
(|l_b| + |u_b|) |z_b| + |z_o|) w`, rounded up. -/
@[step_of productPlane]
def step_planeMargin (w g la ua lb ub za zb zo : 𝕋) : 𝕋 :=
  let wa := addUp (absolute la) (absolute ua)
  let wb := addUp (absolute lb) (absolute ub)
  let size := addUp (addUp (mulUp wa (addUp wb (absolute za))) (mulUp wb (absolute zb)))
    (absolute zo)
  mulUp (mulUp g size) w


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The slopes and the offset of the mixed plane, the offset moved outward. -/
def productPlane (w : 𝕋) (up : Bool) (mix side la ua lb ub za zb zo : 𝕋) : 𝕋 × 𝕋 × 𝕋 :=
  let g := clampUnit mix
  let t := clampUnit side
  -- McCormick's planes: the partner of `l_a` and that of `u_a`
  let b₁ := if up then ub else lb
  let b₂ := if up then lb else ub
  let sa := step_blendDown g t za b₁ b₂
  let sb := step_blendDown g t zb la ua
  -- the slopes' roundings at the largest operands
  let gap := addUp
    (mulUp (subUp (step_blendUp g t za b₁ b₂) sa) (maximum (absolute la) (absolute ua)))
    (mulUp (subUp (step_blendUp g t zb la ua) sb) (maximum (absolute lb) (absolute ub)))
  let margin := step_planeMargin w g la ua lb ub za zb zo
  (sa, sb, if up then
      addUp (addUp (step_blendUp g t zo (neg (mulDown la b₁)) (neg (mulDown ua b₂))) margin) gap
    else subDown (subDown
      (step_blendDown g t zo (neg (mulUp la b₁)) (neg (mulUp ua b₂))) margin) gap)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
