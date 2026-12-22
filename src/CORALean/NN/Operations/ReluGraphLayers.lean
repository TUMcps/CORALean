module

public import CORALean.NN.Definitions.ReluGraph
public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A ReLU network with skip connections as a list of layers

The passes of the verification run over a list of layers, each reading the outputs of the one before
(`ReluLayer`). A network with skip connections is such a list where a layer carries the earlier
outputs on that are still read: rows of the identity, which its ReLU leaves as they are
(`ReluLayer.pass`). So what is proved of a list holds of the graph (`ReluGraph.layers_chainReal`).

The order of operations is CORA.cpp's: a layer for `W x + b`, one per residual, the last one first,
and one that adds them, `((W x + b) + R₁ x₁) + R₂ x₂`. Read backwards (`ZonoNet::linear_t`), an
output's row is what the later layers gave it, then each residual's share, then the source's.

## Inputs
* `n` – the inputs
* `k` – the outputs
* `G` – the network

## Output
* the layers, each reading the outputs of the one before
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The number of the output at place `i` of `Γ`, whose latest output is first: the input is `0`,
the output of layer `j` is `j + 1`. -/
@[step_of ReluGraph.layers]
def ReluGraph.step_number (Γ : List ℕ) (i : Fin Γ.length) : ℕ := Γ.length - 1 - i.val

/-- Whether a layer reads the output number `o`. -/
@[step_of ReluGraph.layers]
def ReluGraph.step_reads {Γ : List ℕ} {k : ℕ} : ReluGraph 𝕋 Γ k → ℕ → Bool
  | .done, _ => false
  | .layer L rest, o => ReluGraph.step_number Γ L.src == o ||
      L.residuals.any (fun r => ReluGraph.step_number Γ r.src == o) || rest.step_reads o

/-- The entries of an output: its number and the entry's. -/
@[step_of ReluGraph.layers]
def ReluGraph.step_block (o m : ℕ) : List (ℕ × ℕ) := (List.range m).map fun i => (o, i)

/-- The map `W` of output number `o` as rows over all entries. -/
@[step_of ReluGraph.layers]
def ReluGraph.step_map {m n : ℕ} (o : ℕ) (W : Mat 𝕋 m n) (i : ℕ) (e : ℕ × ℕ) : 𝕋 :=
  if h : e.1 = o ∧ i < m ∧ e.2 < n then W ⟨i, h.2.1⟩ ⟨e.2, h.2.2⟩ else zero

/-- The layer from the entries `S` to the entries `T`: those of output number `o` by the rows `row`
and the bias `b`, the others carried on. -/
@[step_of ReluGraph.layers]
def ReluGraph.step_layer (S T : List (ℕ × ℕ)) (o : ℕ) (row : ℕ → ℕ × ℕ → 𝕋) (b : ℕ → 𝕋)
    (relu : Bool) : ReluLayer 𝕋 :=
  let W : Vector (Vector 𝕋 S.length) T.length := Vector.ofFn fun i => Vector.ofFn fun j =>
    if T[i].1 = o then row T[i].2 S[j] else if S[j] = T[i] then one else zero
  let d : Vector 𝕋 T.length := Vector.ofFn fun i => if T[i].1 = o then b T[i].2 else zero
  let pass : Vector Bool T.length := Vector.ofFn fun i => T[i].1 != o
  { m := T.length, c := S.length, W := fun i j => (W.get i).get j, b := fun i => d.get i
    relu := relu, pass := fun i => pass.get i }

/-- The layers of the residuals `rs`, the last one first, and then `next`. Before them the entries
are `S`, then `T`; the image of the `q`-th residual, output number `o + q`, comes in front of `T`,
behind those of the residuals after it. -/
@[step_of ReluGraph.layers]
def ReluGraph.step_residuals {Γ : List ℕ} {m : ℕ} (S T : List (ℕ × ℕ)) (o : ℕ) :
    List (GraphResidual 𝕋 Γ m) → (List (ℕ × ℕ) → List (ReluLayer 𝕋)) → List (ReluLayer 𝕋)
  | [], next => next []
  | r :: rs, next => ReluGraph.step_residuals S T (o + 1) rs fun R =>
      let R' := R ++ ReluGraph.step_block o m
      ReluGraph.step_layer (S ++ R ++ T) (S ++ R' ++ T) o
        (ReluGraph.step_map (ReluGraph.step_number Γ r.src) r.R) (fun _ => zero) false :: next R'

/-- The layers of `G` from the entries `S` on. -/
@[step_of ReluGraph.layers]
def ReluGraph.step_run {Γ : List ℕ} {k : ℕ} : ReluGraph 𝕋 Γ k → List (ℕ × ℕ) → List (ReluLayer 𝕋)
  | .done, _ => []
  | .layer (m := m) L rest, S =>
    let o := Γ.length
    let map := ReluGraph.step_map (ReluGraph.step_number Γ L.src) L.W
    let bias (i : ℕ) : 𝕋 := if h : i < m then L.b ⟨i, h⟩ else zero
    -- after the layer: the outputs still read, and its own
    let after := S.filter (fun e => rest.step_reads e.1) ++ ReluGraph.step_block o m
    if L.residuals.isEmpty then
      ReluGraph.step_layer S after o map bias L.relu :: rest.step_run after
    else
      -- 1. the source's image with the bias
      let T := ReluGraph.step_block (o + 1) m
      ReluGraph.step_layer S (S ++ T) (o + 1) map bias false ::
        -- 2. the residuals' images, and 3. the sum of all
        ReluGraph.step_residuals S T (o + 2) L.residuals fun R =>
          ReluGraph.step_layer (S ++ R ++ T) after o
            (fun i e => if o < e.1 ∧ e.2 = i then one else zero) (fun _ => zero) L.relu ::
            rest.step_run after


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluGraph.layers {n k : ℕ} (G : ReluGraph 𝕋 [n] k) : List (ReluLayer 𝕋) :=
  G.step_run (ReluGraph.step_block 0 n)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
