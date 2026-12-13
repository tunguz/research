import DoroIntegration.E6Odd
import DoroIntegration.E6TwistedOdd
import DoroIntegration.E6TwistedEven

/-! # Split and twisted E₆ over every finite field -/

namespace Doro.Imported

open TauCeti

theorem typeE6_entry (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.E6 q,hv⟩) := by
  by_cases hp : q.p = 2
  · exact e6_even q hv hp
  · exact e6_odd q hv hp

theorem twistedE6_entry (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.twistedE6 q,hv⟩) := by
  by_cases hp : q.p = 2
  · exact twistedE6_even q hv hp
  · exact twistedE6_odd q hv hp

end Doro.Imported
