module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A layer of a ReLU network, with float weights
CORA.cpp's layer `{W, b, activation}`: the weights `W` (`m` rows, `c` columns), the bias `b`, and
whether a ReLU follows (`relu`) or nothing (`identity`). A list of them, each reading the outputs of
the one before, is the network the oracle's bound and gradient passes read.
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable (𝕋 : Type) [FloatOps 𝕋]


-- ========================================  MAIN TYPE  ========================================= --

/-- A layer `x ↦ W x + b`, followed by a ReLU where `relu`, with float weights and bias. -/
structure ReluLayer where
  /-- The outputs. -/
  m : ℕ
  /-- The inputs. -/
  c : ℕ
  /-- The weights. -/
  W : Mat 𝕋 m c
  /-- The bias. -/
  b : Vec 𝕋 m
  /-- Whether a ReLU follows. -/
  relu : Bool

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
