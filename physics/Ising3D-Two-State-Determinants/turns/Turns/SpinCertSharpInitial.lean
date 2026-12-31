import Turns.SpinCertSharpData

/-! The integer identity grouped by total weight. -/
namespace Turns.SpinCertSharp
open Data SpinCompute

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked8 : check row weights group8 = true := by
  decide +kernel

theorem checked10 : check row weights group10 = true := by
  decide +kernel

theorem checked12 : check row weights group12 = true := by
  decide +kernel

theorem checked14 : check row weights group14 = true := by
  decide +kernel

theorem checked16 : check row weights group16 = true := by
  decide +kernel

theorem checked18 : check row weights group18 = true := by
  decide +kernel

theorem checked20 : check row weights group20 = true := by
  decide +kernel

theorem checked22 : check row weights group22 = true := by
  decide +kernel

theorem checked24 : check row weights group24 = true := by
  decide +kernel

end Turns.SpinCertSharp
