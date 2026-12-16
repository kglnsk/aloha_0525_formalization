import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel030 : passes (r030,r031) = true := by decide +kernel
theorem panel031 : passes (r031,r032) = true := by decide +kernel
theorem panel032 : passes (r032,r033) = true := by decide +kernel
theorem panel033 : passes (r033,r034) = true := by decide +kernel
theorem panel034 : passes (r034,r035) = true := by decide +kernel
theorem panel035 : passes (r035,r036) = true := by decide +kernel
theorem panel036 : passes (r036,r037) = true := by decide +kernel
theorem panel037 : passes (r037,r038) = true := by decide +kernel
theorem panel038 : passes (r038,r039) = true := by decide +kernel
theorem panel039 : passes (r039,r040) = true := by decide +kernel

end Aloha.Tests
