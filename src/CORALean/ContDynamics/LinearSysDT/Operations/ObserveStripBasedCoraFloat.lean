module

public import CORALean.ContDynamics.LinearSysDT.Definitions.ObserveStripCutCora
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's strip-based observers, in floats

CORA.cpp's strip-based observers (`priv_observe_strip`: FRad-A, FRad-B, PRad-A to PRad-D, VolMin-B)
in its order, so that a run at nearest is CORA.cpp's bit for bit. The strips are `|C x - (y - c_V)|
≤ σ`, `σ` the radius of the box of `V`; `X₀` is cut by `y(0)`, then the prediction `A R + d(k) + W`
by `y(k+1)`, reduced to the order `ρ` (Girard's) [1, Eq. 4]. The cut: one by one at FRad-A's gain
[3, Eq. 38], at the columns of a gain (PRad-A), all at once at a gain (PRad-B to -D; FRad-B's needs
an inverse and is an input), or by the candidate of [4] (VolMin-B; the choice needs singular values
and is an input). A strip is cut at `Λ` as [2, Prop. 6]: the center `c + Λ (y - C c)`, the
generators `(I - Λ C) G`, then `Λ diag(σ)`.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `cut` – the cut of the steps
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope, mapped by `E`
* `V` – the noise zonotope, mapped by `F`
* `ρ` – the order of the estimates
* `y` – the measurements without the known part of the output
* `d` – the known parts of the steps

## Output
* the estimates, one per measurement

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
* [2] [V. T. H. Le, C. Stoica, T. Alamo, E. F. Camacho and D. Dumur. "Zonotopic guaranteed state
      estimation for uncertain systems". Automatica,
      2013.](../../../../../references/2013/le-automatica-zonotopic-estimation.md)
* [3] [A. Alanwar, J. J. Rath, H. Said, K. H. Johansson and M. Althoff. "Distributed Set-Based
      Observers Using Diffusion Strategies". Journal of the Franklin Institute,
      2023.](../../../../../references/2023/alanwar-jfi-diffusion-observers.md)
* [4] [J. M. Bravo, T. Alamo and E. F. Camacho. "Bounded error identification of systems with
      time-varying parameters". IEEE Transactions on Automatic Control,
      2006.](../../../../../references/2006/bravo-tac-bounded-error-identification.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- The half-widths of the strips: the radius of the box of `V`, each generator's absolute value
summed from the last. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_stripWidthsCoraFloat (V : Zonotope (Vec 𝕋 p)) : Vec 𝕋 p :=
  fun i => sumUp fun j => absolute (V.G j i)

/-- The gain of FRad-A for the strip of the row `c` and the half-width `s`: `G Gᵀ c / (c G Gᵀ c +
s²)`, `G Gᵀ` and both products summed from the last term. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_gainAlamoFRadCoraFloat (c : Vec 𝕋 n) (s : 𝕋) (Z : Zonotope (Vec 𝕋 n)) : Mat 𝕋 n 1 :=
  let GG : Mat 𝕋 n n := fun a b => sumDown fun j => mulDown (Z.G j a) (Z.G j b)
  let num : Vec 𝕋 n := mulVecDown GG c
  let den := addDown (dotDown c num) (mulDown s s)
  fun a _ => divDown (num a) den

/-- The zonotope `Z` cut by the strips `|C x - y| ≤ σ` at the gain `Λ`: the center `c + Λ (y - C
c)`, the generators `(I - Λ C) G` and then `Λ diag(σ)`, every product summed from the last term. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_intersectStripCoraFloat {q : ℕ} (C : Mat 𝕋 q n) (σ y : Vec 𝕋 q) (Λ : Mat 𝕋 n q)
    (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let IM : Mat 𝕋 n n := fun a b =>
    subDown (if a = b then one else zero) (sumDown fun i => mulDown (Λ a i) (C i b))
  let innovation : Vec 𝕋 q := fun i => subDown (y i) (mulVecDown C Z.c i)
  { h := Z.h + q
    c := fun a => addDown (Z.c a) (mulVecDown Λ innovation a)
    G := Fin.append (fun j => mulVecDown IM (Z.G j)) (fun i a =>
      sumDown fun l => mulDown (Λ a l) (if l = i then σ i else zero))
    I_error := Z.I_error }

/-- The strips cut one by one, strip `i` at the gain `gain i Z` of the zonotope it cuts. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_cutOneByOneCoraFloat (C : Mat 𝕋 p n) (σ : Vec 𝕋 p)
    (gain : Fin p → Zonotope (Vec 𝕋 n) → Mat 𝕋 n 1) (Z : Zonotope (Vec 𝕋 n)) (y : Vec 𝕋 p) :
    Zonotope (Vec 𝕋 n) :=
  (List.finRange p).foldl (fun R i => Zonotope.materialise (step_intersectStripCoraFloat
    (fun _ j => C i j) (fun _ => σ i) (fun _ => y i) (gain i R) R)) Z

/-- The candidate of VolMin-B for the strip of the row `c`, the half-width `s` and the measurement
`yi` along the generator `j`: every generator minus its share along `g_j`, `g_j` scaled to the
width of the strip, the center moved onto the strip along `g_j`. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_bravoCandidateCoraFloat (c : Vec 𝕋 n) (s yi : 𝕋) (Z : Zonotope (Vec 𝕋 n))
    (j : Fin Z.h) : Zonotope (Vec 𝕋 n) :=
  let a : Fin Z.h → 𝕋 := fun l => dotDown c (Z.G l)
  let r : Fin Z.h → 𝕋 := fun l => divDown (a l) (a j)
  let t := divDown (subDown yi (dotDown c Z.c)) (a j)
  { h := Z.h
    c := fun i => addDown (Z.c i) (mulDown (Z.G j i) t)
    G := fun l i => if l = j then mulDown (Z.G j i) (divDown s (a j))
      else subDown (Z.G l i) (addDown (mulDown (Z.G j i) (r l)) zero)
    I_error := Z.I_error }

/-- The strips cut one by one by VolMin-B, strip `i` by the candidate along the generator `choice
i` (none, or no such generator: the zonotope itself). -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_cutBravoCoraFloat (C : Mat 𝕋 p n) (σ : Vec 𝕋 p) (choice : Fin p → Option ℕ)
    (Z : Zonotope (Vec 𝕋 n)) (y : Vec 𝕋 p) : Zonotope (Vec 𝕋 n) :=
  (List.finRange p).foldl (fun R i => match choice i with
    | some j => if h : j < R.h then
        Zonotope.materialise (step_bravoCandidateCoraFloat (C i) (σ i) (y i) R ⟨j, h⟩) else R
    | none => R) Z

/-- The cut of step `k` of `Z` by the strips of the measurement `y` and the half-widths `σ`. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_cutCoraFloat (C : Mat 𝕋 p n) (σ : Vec 𝕋 p) (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p)
    (k : ℕ) (Z : Zonotope (Vec 𝕋 n)) (y : Vec 𝕋 p) : Zonotope (Vec 𝕋 n) :=
  match cut with
  | .alamoFRad =>
    step_cutOneByOneCoraFloat C σ (fun i => step_gainAlamoFRadCoraFloat (C i) (σ i)) Z y
  | .columns L => step_cutOneByOneCoraFloat C σ (fun i _ a _ => L k a i) Z y
  | .gain L => Zonotope.materialise (step_intersectStripCoraFloat C σ y (L k) Z)
  | .bravo choice => step_cutBravoCoraFloat C σ (choice k) Z y

/-- The estimates after the first: the prediction `A R + d + W` cut by the next measurement less
`c_V` and reduced to the order `ρ`, the cut of step `k` first. -/
@[step_of LinearSysDT.observeStripBasedCoraFloat]
def step_runCoraFloat (A : Mat 𝕋 n n) (cut : ℕ → Zonotope (Vec 𝕋 n) → Vec 𝕋 p → Zonotope (Vec 𝕋 n))
    (W : Zonotope (Vec 𝕋 n)) (cV : Vec 𝕋 p) (ρ : ℕ) :
    ℕ → Zonotope (Vec 𝕋 n) → List (Vec 𝕋 p × Vec 𝕋 n) → List (Zonotope (Vec 𝕋 n))
  | _, _, [] => []
  | k, R, (y, d) :: rest =>
    let predicted := Zonotope.materialise
      (Zonotope.plus (Zonotope.plus (Zonotope.mtimes A R) (Zonotope.point d)) W)
    let R' := Zonotope.materialise
      (Zonotope.reduceGirard (cut k predicted fun i => subDown (y i) (cV i)) ρ)
    R' :: step_runCoraFloat A cut W cV ρ (k + 1) R' rest

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The estimates, one per measurement: `X₀` cut by the first, then the cut predictions. -/
def LinearSysDT.observeStripBasedCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n)
    (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p) (X₀ W : Zonotope (Vec 𝕋 n))
    (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ) (y : List (Vec 𝕋 p)) (d : List (Vec 𝕋 n)) :
    List (Zonotope (Vec 𝕋 n)) :=
  let σ := LinearSysDT.step_stripWidthsCoraFloat V
  let cutAt := LinearSysDT.step_cutCoraFloat C σ cut
  match y with
  | [] => []
  | y₀ :: ys =>
    let R₀ := cutAt 0 X₀ fun i => subDown (y₀ i) (V.c i)
    R₀ :: LinearSysDT.step_runCoraFloat A cutAt W V.c ρ 1 R₀ (ys.zip d)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
