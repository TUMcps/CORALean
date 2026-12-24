module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Definitions.SetBasedNetSplit
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# A bounding of the set-based verification

What CORA.cpp's `bounding_method` adds to the check of [1, Alg. 1, l. 6-8]: from the boxes of a
batch with the zonotope's lower bounds of the rows (`SetBasedNet.rowLowerBounds`) it gives each
box's better lower bounds and the polytopes it excludes. `KeepsReached` is all that
`SetBasedNet.verify` needs of it: a polytope that some input of the box may reach is never
excluded. How the bounds came about (CROWN's lines, slopes from an ascent) does not matter.

## Inputs
* `𝕋` – the dtype
* `n` – the inputs

## Output
* the type of the boundings

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- From the boxes of a batch, each its center, radii, case, lower bounds of the rows and the sides
it remembers, per box its lower bounds after the bounding, whether it excludes each polytope, and
the rows' bounds that its steps on the slopes took, which only report. -/
abbrev SetBasedNet.Bounding (𝕋 : Type) (n : ℕ) : Type :=
  List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List SetBasedNet.Side) →
    List (Array 𝕋 × List Bool × List (Array 𝕋))

/-- Whether the lower bounds of the box `S` hold for `f` at every input of the box on its sides,
`H a z` whether `z` is on the side `a`. -/
def SetBasedNet.RowsHold (H : SetBasedNet.Side → Vec ℝ n → Prop) (f : Vec ℝ n → Vec ℝ k)
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (S : Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List SetBasedNet.Side) : Prop :=
  ∀ z : Vec ℝ n, (∀ j, |z j - toReal (S.1.get j)| ≤ toReal (S.2.1.get j)) →
    (∀ a ∈ S.2.2.2.2, H a z) → ∀ p (i : Fin K), toReal (S.2.2.2.1.getD (p.val * K + i.val) zero) ≤
        ∑ j, toReal (A p i j) * f z j - toReal (b p i)

/-- Whether the flags `e` leave open every polytope of case `c` that `f` reaches, up to the margin,
from the box `(x, r)` on the sides `σ`. -/
def SetBasedNet.KeepsReached (H : SetBasedNet.Side → Vec ℝ n → Prop) (f : Vec ℝ n → Vec ℝ k)
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋) (x r : Vector 𝕋 n)
    (c : ℕ) (σ : List SetBasedNet.Side) (e : List Bool) : Prop :=
  ∀ z : Vec ℝ n, (∀ j, |z j - toReal (x.get j)| ≤ toReal (r.get j)) → (∀ a ∈ σ, H a z) →
    ∀ p, pc p = c → (∀ i, ∑ j, toReal (A p i j) * f z j - toReal (b p i) ≤ toReal margin) →
      e.getD p.val true = false

/-- Whether the bounding `B` is sound for `f`: on boxes whose lower bounds hold, box by box it
excludes no polytope that `f` reaches. -/
def SetBasedNet.Bounding.KeepsReached (B : SetBasedNet.Bounding 𝕋 n)
    (H : SetBasedNet.Side → Vec ℝ n → Prop) (f : Vec ℝ n → Vec ℝ k) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋) : Prop :=
  ∀ sets, (∀ S ∈ sets, SetBasedNet.RowsHold H f A b S) → List.Forall₂ (fun S T =>
    SetBasedNet.KeepsReached H f A b pc margin S.1 S.2.1 S.2.2.1 S.2.2.2.2 T.2.1) sets (B sets)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
