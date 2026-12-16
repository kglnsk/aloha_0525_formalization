import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel000 : passes (r000,r001) = true := by decide +kernel
theorem panel001 : passes (r001,r002) = true := by decide +kernel
theorem panel002 : passes (r002,r003) = true := by decide +kernel
theorem panel003 : passes (r003,r004) = true := by decide +kernel
theorem panel004 : passes (r004,r005) = true := by decide +kernel
theorem panel005 : passes (r005,r006) = true := by decide +kernel
theorem panel006 : passes (r006,r007) = true := by decide +kernel
theorem panel007 : passes (r007,r008) = true := by decide +kernel
theorem panel008 : passes (r008,r009) = true := by decide +kernel
theorem panel009 : passes (r009,r010) = true := by decide +kernel

end Aloha.Tests
