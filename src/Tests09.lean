import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel090 : passes (r090,r091) = true := by decide +kernel
theorem panel091 : passes (r091,r092) = true := by decide +kernel
theorem panel092 : passes (r092,r093) = true := by decide +kernel
theorem panel093 : passes (r093,r094) = true := by decide +kernel
theorem panel094 : passes (r094,r095) = true := by decide +kernel
theorem panel095 : passes (r095,r096) = true := by decide +kernel
theorem panel096 : passes (r096,r097) = true := by decide +kernel
theorem panel097 : passes (r097,r098) = true := by decide +kernel
theorem panel098 : passes (r098,r099) = true := by decide +kernel
theorem panel099 : passes (r099,r100) = true := by decide +kernel

end Aloha.Tests
