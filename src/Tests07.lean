import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel070 : passes (r070,r071) = true := by decide +kernel
theorem panel071 : passes (r071,r072) = true := by decide +kernel
theorem panel072 : passes (r072,r073) = true := by decide +kernel
theorem panel073 : passes (r073,r074) = true := by decide +kernel
theorem panel074 : passes (r074,r075) = true := by decide +kernel
theorem panel075 : passes (r075,r076) = true := by decide +kernel
theorem panel076 : passes (r076,r077) = true := by decide +kernel
theorem panel077 : passes (r077,r078) = true := by decide +kernel
theorem panel078 : passes (r078,r079) = true := by decide +kernel
theorem panel079 : passes (r079,r080) = true := by decide +kernel

end Aloha.Tests
