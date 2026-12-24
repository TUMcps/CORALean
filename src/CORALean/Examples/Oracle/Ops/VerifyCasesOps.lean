import CORALean.NN.Operations.SetBasedNetCaseChunks
import CORALean.NN.Operations.SetBasedNetInnerBox
import CORALean.NN.Operations.SetBasedNetOuterBox
import CORALean.Examples.Oracle.Ops.Binary32
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The op `neuralNetwork.verifyCases`: the boxes and the chunks of CORA.cpp's verification

What `NeuralNetwork::verify` does to a property before it bounds: the box of every case joined with
its ends rounded to binary32 (`SetBasedNet.outerBox`), and the cases in chunks of at most `max_rows`
rows (`SetBasedNet.caseChunks`), `K` rows for each polytope of `cases`. A verdict on those boxes is
one on the property's (`SetBasedNet.holdsOnBoxes_of_outerBox`), and one on every chunk is one on all
cases (`SetBasedNet.holdsOnBoxes_of_caseChunks`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the ends of the boxes, `lo` and `hi`, those of the binary32 boxes in which counterexamples are
  searched (`SetBasedNet.innerBox`), and the cases of every chunk, `chunks`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The boxes that the bounds take and the chunks of the cases. -/
def verifyCasesOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyCases"
  checkFields op req ["lo", "hi", "K", "cases", "max_rows"]
  let L ← parseMatDyn dops.readExact (← field req "lo")
  let ⟨r, U⟩ ← parseMatColsFixed dops.readExact L.c (← field req "hi")
  if h : r = L.r then
    -- every end's rounding first, for its error
    for i in List.finRange L.r do
      for j in List.finRange L.c do
        let _ ← toBinary32 dops "nearest" (L.M i j)
        let _ ← toBinary32 dops "nearest" (U (Fin.cast h.symm i) j)
    let round32 := roundings32 dops
    let box (i : Fin L.r) := SetBasedNet.outerBox round32.near (L.M i) (U (Fin.cast h.symm i))
    let search (i : Fin L.r) := SetBasedNet.innerBox round32 (L.M i) (U (Fin.cast h.symm i))
    -- the chunks
    let K ← natField req "K"
    let cases ← natArrField req "cases"
    if cases.any (L.r ≤ ·) then throw s!"{op}: a polytope of a case without a box"
    let chunks := SetBasedNet.caseChunks (fun c => (cases.toList.count c) * K)
      (← natField req "max_rows") L.r
    pure [("lo", printMat dops.showExact fun i => (box i).1),
      ("hi", printMat dops.showExact fun i => (box i).2),
      ("search_lo", printMat dops.showExact fun i => (search i).1.get),
      ("search_hi", printMat dops.showExact fun i => (search i).2.get),
      ("chunks", Lean.toJson chunks)]
  else throw s!"{op}: `lo` and `hi` need one row per case each"

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
