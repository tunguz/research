import Turns.SpinCertSharpData

/-! The integer identity grouped by total weight. -/
namespace Turns.SpinCertSharp
open Data SpinCompute

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked32 : check row weights group32 = true := by
  decide +kernel

end Turns.SpinCertSharp
