/-!
# Truth values on the wire

`WireTruth` is how the signal ops read and print a truth value: CORA's integer code of it, and the
words an error message names the values with. Its instances sit beside the codec, `SignalCodec`.
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle


-- ========================================  MAIN TYPE  ========================================= --

/-- A truth value of the wire: its code and the values a code names. -/
class WireTruth (V : Type) where
  code : V → Nat
  ofCode? : Nat → Option V
  /-- What the values are, for an error message. -/
  kind : String

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
