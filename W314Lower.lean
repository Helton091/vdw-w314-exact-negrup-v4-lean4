module

public import NegRupEngineV4

@[expose] public section

/-!
# Pure-Init Lower-Bound Witness for `W(3, 14) > 185`

Certifies the 29-red-vertex bitmask `R14` on `{0, ..., 184}` via `NegRupV4.lower` and
`decide +kernel`, depending strictly on `[propext]`.
-/

namespace NegRupV4

/-- Explicit red bitmask on `{0, ..., 184}` (`|R| = 29`) avoiding red 3-APs and blue 14-APs. -/
def R14 : Nat := 0x50006080805008080310004c00a0804140088006100420

/-- Pure-`Init` lower bound witness `Valid 185 14 R14.testBit`. -/
theorem L14 : Valid 185 14 R14.testBit :=
  lower (by decide) (by decide +kernel) (by decide +kernel)

end NegRupV4
