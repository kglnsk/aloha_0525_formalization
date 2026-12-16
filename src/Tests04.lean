import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel040 : passes (r040,r041) = true := by decide +kernel
theorem panel041 : passes (r041,r042) = true := by decide +kernel
theorem panel042 : passes (r042,r043) = true := by decide +kernel
theorem panel043 : passes (r043,r044) = true := by decide +kernel
theorem panel044 : passes (r044,r045) = true := by decide +kernel
theorem panel045 : passes (r045,r046) = true := by decide +kernel
theorem panel046 : passes (r046,r047) = true := by decide +kernel
theorem panel047 : passes (r047,r048) = true := by decide +kernel
theorem panel048 : passes (r048,r049) = true := by decide +kernel
theorem panel049 : passes (r049,r050) = true := by decide +kernel

end Aloha.Tests
