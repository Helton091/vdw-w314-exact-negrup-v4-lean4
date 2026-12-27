module

public import NegRupEngineV4
public import W314Upper
public import W314Lower

@[expose] public section

/-!
# Pure-Init Exact Mixed van der Waerden Theorem `NegRupV4.Exact 186 14`

Combines the 64-shard upper-bound refutation `U14` and the explicit 185-point witness `L14`
into `NegRupV4.X14 : NegRupV4.Exact 186 14` with zero Mathlib dependencies and `[propext]`
as its sole foundational assumption.
-/

namespace NegRupV4

/-- Exact finite determination `W(3, 14) = 186` in pure `Init` (`[propext]` only). -/
theorem X14 : Exact 186 14 :=
  ⟨U14, R14.testBit, L14⟩

end NegRupV4
