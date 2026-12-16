import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel060 : passes (r060,r061) = true := by decide +kernel
theorem panel061 : passes (r061,r062) = true := by decide +kernel
theorem panel062 : passes (r062,r063) = true := by decide +kernel
theorem panel063 : passes (r063,r064) = true := by decide +kernel
theorem panel064 : passes (r064,r065) = true := by decide +kernel
theorem panel065 : passes (r065,r066) = true := by decide +kernel
theorem panel066 : passes (r066,r067) = true := by decide +kernel
theorem panel067 : passes (r067,r068) = true := by decide +kernel
theorem panel068 : passes (r068,r069) = true := by decide +kernel
theorem panel069 : passes (r069,r070) = true := by decide +kernel

end Aloha.Tests
