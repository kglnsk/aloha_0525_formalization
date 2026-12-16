import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel100 : passes (r100,r101) = true := by decide +kernel
theorem panel101 : passes (r101,r102) = true := by decide +kernel
theorem panel102 : passes (r102,r103) = true := by decide +kernel
theorem panel103 : passes (r103,r104) = true := by decide +kernel
theorem panel104 : passes (r104,r105) = true := by decide +kernel
theorem panel105 : passes (r105,r106) = true := by decide +kernel
theorem panel106 : passes (r106,r107) = true := by decide +kernel
theorem panel107 : passes (r107,r108) = true := by decide +kernel
theorem panel108 : passes (r108,r109) = true := by decide +kernel

end Aloha.Tests
