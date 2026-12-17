module

public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.Specification.STL.Operations.TreeIsLinearPredicate

@[expose] public section

/-!
# convert2set of a linear predicate, at float, in CORA.cpp's order

CORA.cpp's `Stl::convert2set` on a conjunction of linear comparisons: one row per comparison, in
order, of `s (c₁ - c₂) x ≤ s (d₂ - d₁)` with `s = 1` for `<`, `<=` and `-1` for `>`, `>=`, where
`c x + d` is CORA.cpp's `aux_affine` of each side (a product scales the coefficients and the
offset by its number, a sum or a difference adds `±1` times the other side's). The dimension is
the largest variable index plus one, at least one. Every operation is the float operation of
`FloatOps` (to nearest at `nearest`); the slacks are zero, as CORA.cpp's polytope has none. A
formula that is not a linear predicate is `none`; CORA.cpp makes it a level set.

## Inputs
* `φ` – formula

## Output
* the polytope of the predicate and its dimension, or none
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Stl::convert2set()` of CORA.cpp on a linear predicate. -/
def STL.Tree.convert2setFloat (φ : STL.Tree 𝕋 𝕋 n) : Option (Σ k : ℕ, HPolytope 𝕋 (Vec 𝕋 k)) :=
  -- the comparisons of the conjunction in order, and the largest variable index plus one
  let rec cube : STL.Tree 𝕋 𝕋 n → List (STL.Cmp × STL.Expr 𝕋 n × STL.Expr 𝕋 n)
    | .cmp op e₁ e₂ => [(op, e₁, e₂)]
    | .and φ ψ => cube φ ++ cube ψ
    | _ => []
  let rec top : STL.Expr 𝕋 n → ℕ
    | .var i => i.val + 1
    | .num _ => 0
    | .pow e _ => top e
    | .add e₁ e₂ | .sub e₁ e₂ | .mul e₁ e₂ => max (top e₁) (top e₂)
  -- aux_affine: the coefficients (all zero past the variables) and the offset; c₁ ± c₂, d₁ ± d₂
  let sumOf (s : 𝕋) (a b : (ℕ → 𝕋) × 𝕋) : (ℕ → 𝕋) × 𝕋 :=
    (fun j => addUp (a.1 j) (mulUp s (b.1 j)), addUp a.2 (mulUp s b.2))
  let rec affine : STL.Expr 𝕋 n → (ℕ → 𝕋) × 𝕋
    | .num c => (fun _ => zero, c)
    | .var i => (fun j => if j = i.val then one else zero, zero)
    | .mul (.num a) e | .mul e (.num a) =>
      let (c, d) := affine e
      (fun j => mulUp a (c j), mulUp a d)
    | .add e₁ e₂ => sumOf one (affine e₁) (affine e₂)
    | .sub e₁ e₂ => sumOf (neg one) (affine e₁) (affine e₂)
    | _ => (fun _ => zero, zero)
  -- the rows s (c₁ - c₂) x <= s (d₂ - d₁)
  let comps := cube φ
  let k := max 1 (comps.foldl (fun t (_, e₁, e₂) => max t (max (top e₁) (top e₂))) 0)
  let rows : List ((Fin k → 𝕋) × 𝕋) := comps.map fun (op, e₁, e₂) =>
    let (c₁, d₁) := affine e₁
    let (c₂, d₂) := affine e₂
    let s : 𝕋 := match op with
      | .lt | .le => one
      | _ => neg one
    ((fun j : Fin k => mulUp s (subUp (c₁ j.val) (c₂ j.val))), mulUp s (subUp d₂ d₁))
  if !φ.isLinearPredicate then none else
  some ⟨k, HPolytope.mk rows.length (fun i => (rows.get i).1) (fun i => (rows.get i).2) 0
    Fin.elim0 Fin.elim0 (fun _ => zero) Fin.elim0 ⟨fun _ => zero, fun _ => zero⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
