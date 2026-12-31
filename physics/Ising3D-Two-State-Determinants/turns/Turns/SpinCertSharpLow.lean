import Turns.SpinCertSharpData

/-! The integer identity grouped by total weight. -/
namespace Turns.SpinCertSharp
open Data SpinCompute

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked26 : check row weights group26 = true := by
  decide +kernel

theorem checked28 : check row weights group28 = true := by
  decide +kernel

theorem checked30 : check row weights group30 = true := by
  decide +kernel

end Turns.SpinCertSharp
