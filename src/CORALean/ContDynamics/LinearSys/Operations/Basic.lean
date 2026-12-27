module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZono
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `ContDynamics/LinearSys/Operations`: small declarations

Girard's metric, by which the reductions of the input's solution rank its generators, and what the
search of the zonotope verification computes with: a dot product in CORA.cpp's order, the
generators of an output set, and the vertices of the ball its inner approximation is eroded by.

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ===============================  `LinearSys.verifyBallCopies`  =============================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The vertices `±ρ eᵢ` of the 1-norm ball of radius `ρ` in `n` dimensions: `2 n`, or one for
`ρ = 0`. -/
def LinearSys.verifyBallCopies (n : ℕ) (ρ : 𝕋) : ℕ := if ltStrict zero ρ then 2 * n else 1


-- ===============================  `LinearSys.verifyBallVertex`  =============================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Vertex `k` of the ball: `ρ e_{k/2}` for an even `k`, `-ρ e_{k/2}` for an odd one. -/
def LinearSys.verifyBallVertex (ρ : 𝕋) (k : ℕ) : Vec 𝕋 n :=
  fun i => if i = k / 2 then (if k % 2 = 0 then ρ else neg ρ) else zero


-- ================================  `LinearSys.verifyDotFloat`  ================================ --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `a'x` summed from the first entry on, rounded up. -/
def LinearSys.verifyDotFloat (a x : Vec 𝕋 n) : 𝕋 :=
  (List.finRange n).foldl (fun s i => addUp s (mulUp (a i) (x i))) zero


-- ==============================  `LinearSys.verifyGirardFloat`  =============================== --
-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Girard's metric `Σᵢ |gᵢ| - maxᵢ |gᵢ|`, both folds from the first entry. -/
def LinearSys.verifyGirardFloat (g : Vec 𝕋 n) : 𝕋 :=
  subUp ((List.finRange n).foldl (fun acc i => addUp acc (absolute (g i))) zero)
    ((List.finRange n).foldl (fun acc i => maximum acc (absolute (g i))) zero)


-- =================================  `LinearSys.verifyShrink`  ================================= --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `0.9` as a double, the least a refinement of the zonotope verification shrinks its error by. -/
def LinearSys.verifyShrink : ℚ := 8106479329266893 / 2 ^ 53


-- ===============================  `LinearSys.verifyWidthFloat`  =============================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `Σⱼ |a'gⱼ|` rounded up: the magnitude of each product covers it rounded either way. -/
def LinearSys.verifyWidthFloat (a : Vec 𝕋 n) (gs : List (Vec 𝕋 n)) : 𝕋 :=
  gs.foldl (fun s g => addUp s (maximum (absolute (LinearSys.verifyDotFloat a g))
    (absolute (LinearSys.verifyDotFloat (-a) g)))) zero


-- ============================  `LinearSys.VerifyZono.generators`  ============================= --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The generators of the set and of its box, an axis of width 0 left out. -/
def LinearSys.VerifyZono.generators (Z : LinearSys.VerifyZono 𝕋 n) : List (Vec 𝕋 n) :=
  Z.G ++ ((List.finRange n).filter fun i => !(le (Z.r i) zero && le zero (Z.r i))).map fun i k =>
    if k = i then Z.r i else zero

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
