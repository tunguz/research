import Turns.SpinCertSharpHigh
import Turns.SpinCertSharpMiddle
import Turns.SpinCertSharpLow
import Turns.SpinCertSharpInitial

/-!
# Sharp spinor obstruction by exact multiplication

The fourteen checks verify the full polynomial identity. A separate
permutation check ensures that the same multiplier labels appear on each
side, with exactly one extra term for the obstruction.
-/

namespace Turns.SpinCertSharp
open Data SpinCompute

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem certificate14 : Certificate row := by
  refine ⟨weights,den,groups,by decide +kernel,rfl,by decide +kernel,?_⟩
  intro g hg
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked8
  · exact checked10
  · exact checked12
  · exact checked14
  · exact checked16
  · exact checked18
  · exact checked20
  · exact checked22
  · exact checked24
  · exact checked26
  · exact checked28
  · exact checked30
  · exact checked32
  · exact checked34

end Turns.SpinCertSharp
