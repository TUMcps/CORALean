module

public import CORALean.ContDynamics.NonlinearSysDT.Theorems.ComputeGOFloatOuterOfEnclosesAt

@[expose] public section

/-!
# The float GO parameters enclose the real ones

For float models `fm` of the field and `om` of the output equation that enclose them with their
Jacobians, everything `computeGO` returns from the real value of a float start under the real
value of a float reference input lies in what `computeGOFloat` returns: the reference run `x`,
`y` and the parameters `A{k}`, `B{k,j}`, `F{k,j}`, `C{k}`, `D{k,j}`, `E{k,j}`. An outer statement;
with `computeGO_state` and `computeGO_output` it encloses the deviation of every run, the
linearization errors `L_j` aside.

## Inputs
* `sys` – system
* `fm` – float field model
* `om` – float output model
* `x0` – initial point
* `u_ref` – reference input
* `k` – step
* `j` – earlier step

## Hypotheses
* `hf` – field model encloses field
* `ho` – output model encloses output

## Conclusion
* every real parameter lies in its float enclosure
-/

-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   14-October-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.computeGOFloat_outer (sys : NonlinearSysDT n m)
    {fm : NonlinearSysDT.FloatJacModel 𝕋 n m n} (hf : fm.Encloses sys.f)
    {om : NonlinearSysDT.FloatJacModel 𝕋 n m sys.q} (ho : om.Encloses sys.g)
    (x0 : Vec 𝕋 n) (u_ref : ℕ → Vec 𝕋 m) (k j : ℕ) : -- --- CONCL ---
    let G := sys.computeGO (toRealVec x0) (fun i => toRealVec (u_ref i))
    let F := NonlinearSysDT.computeGOFloat fm om x0 u_ref
    G.x k ∈ (F.x k).toSet ∧ G.y k ∈ (F.y k).toSet ∧ G.A k ∈ (F.A k).toSet ∧
      G.B k j ∈ (F.B k j).toSet ∧ G.F k j ∈ (F.F k j).toSet ∧
      G.C k ∈ (F.C k).toSet ∧ G.D k j ∈ (F.D k j).toSet ∧
      G.E k j ∈ (F.E k j).toSet := by -- --- PROOF ---
  intro G F
  exact sys.computeGOFloat_outer_of_enclosesAt x0 u_ref
    (fun _ _ => ⟨hf.f_mem _ _, hf.jacX_mem _ _, hf.jacU_mem _ _⟩)
    (fun _ _ => ⟨ho.f_mem _ _, ho.jacX_mem _ _, ho.jacU_mem _ _⟩) j

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
