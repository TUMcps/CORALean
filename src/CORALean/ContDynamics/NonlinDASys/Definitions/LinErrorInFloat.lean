module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Tensor

@[expose] public section

/-!
# What the linearization error of CORA.cpp's DAE step takes, over floats

The data of `priv_dae_lin_error` (CORA.cpp): the point of the linearization `x*, y*, u*`, `g*`,
the blocks `D = ∂g/∂x`, `E = ∂g/∂u`, `F⁻¹` and `C F⁻¹`; a decomposition into subsystems by their
selection matrices; the second derivatives that `hessian_enclosure` returned at a box, per entry
none (zero) or its bounds. What one remainder (of the whole system or of a subsystem) gives, and
what the error gives: the box the derivatives were asked for, the sets and their bounds.
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The linearization of `n` states, `p` algebraic variables and `m` inputs. -/
structure NonlinDASys.LinErrorPointIn (𝕋 : Type) (n p m : ℕ) where
  xStar : Vec 𝕋 n
  yStar : Vec 𝕋 p
  uStar : Vec 𝕋 m
  gStar : Vec 𝕋 p
  D : Mat 𝕋 p n
  E : Mat 𝕋 p m
  Finv : Mat 𝕋 p p
  CFinv : Mat 𝕋 n p

/-- A subsystem of `ni` states, `pi` algebraic variables and `mi` inputs: the selection matrices
of its states `X`, algebraic variables `Y`, and inputs from the voltages `Uv`, from the algebraic
variables `Uy` and from the inputs `Uu`. -/
structure NonlinDASys.SubsystemIn (𝕋 : Type) (n p m nv : ℕ) where
  ni : ℕ
  pi : ℕ
  mi : ℕ
  X : Mat 𝕋 ni n
  Y : Mat 𝕋 pi p
  Uv : Mat 𝕋 mi nv
  Uy : Mat 𝕋 mi p
  Uu : Mat 𝕋 mi m

/-- A decomposition: the constant voltages and the subsystems. -/
structure NonlinDASys.DecompositionIn (𝕋 : Type) (n p m : ℕ) where
  nv : ℕ
  vGen : Vec 𝕋 nv
  subsystems : List (NonlinDASys.SubsystemIn 𝕋 n p m nv)

/-- The second derivatives at a box: entry `(i d + j) d + k` of row `i`, none for a zero. -/
structure NonlinDASys.HessianIn (𝕋 : Type) where
  f : Array (Option (𝕋 × 𝕋))
  g : Array (Option (𝕋 × 𝕋))

/-- The box the second derivatives are asked for: of the states, the algebraic variables and the
inputs, each by its lower and upper ends. -/
structure NonlinDASys.LinErrorBox (𝕋 : Type) where
  x : List 𝕋 × List 𝕋
  y : List 𝕋 × List 𝕋
  u : List 𝕋 × List 𝕋

/-- One remainder: the midpoint sets of `f` and `g` on common generators, their radii, the box. -/
structure NonlinDASys.RemainderOut (𝕋 : Type) (n p : ℕ) where
  xMid : Zonotope (Vec 𝕋 n)
  yMid : Zonotope (Vec 𝕋 p)
  xRad : Vec 𝕋 n
  yRad : Vec 𝕋 p
  box : NonlinDASys.LinErrorBox 𝕋

/-- The error: its set and bound, the bounds of the errors of `f` and `g`, the algebraic
variables, and the boxes of the second derivatives in the order they were asked for. -/
structure NonlinDASys.LinErrorOut (𝕋 : Type) (n p : ℕ) where
  set : Zonotope (Vec 𝕋 n)
  bound : Vec 𝕋 n
  boundX : Vec 𝕋 n
  boundY : Vec 𝕋 p
  algebraic : Zonotope (Vec 𝕋 p)
  boxes : List (NonlinDASys.LinErrorBox 𝕋)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
