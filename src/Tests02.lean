import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel020 : passes (r020,r021) = true := by decide +kernel
theorem panel021 : passes (r021,r022) = true := by decide +kernel
theorem panel022 : passes (r022,r023) = true := by decide +kernel
theorem panel023 : passes (r023,r024) = true := by decide +kernel
theorem panel024 : passes (r024,r025) = true := by decide +kernel
theorem panel025 : passes (r025,r026) = true := by decide +kernel
theorem panel026 : passes (r026,r027) = true := by decide +kernel
theorem panel027 : passes (r027,r028) = true := by decide +kernel
theorem panel028 : passes (r028,r029) = true := by decide +kernel
theorem panel029 : passes (r029,r030) = true := by decide +kernel

end Aloha.Tests
