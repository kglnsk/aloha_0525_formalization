import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel010 : passes (r010,r011) = true := by decide +kernel
theorem panel011 : passes (r011,r012) = true := by decide +kernel
theorem panel012 : passes (r012,r013) = true := by decide +kernel
theorem panel013 : passes (r013,r014) = true := by decide +kernel
theorem panel014 : passes (r014,r015) = true := by decide +kernel
theorem panel015 : passes (r015,r016) = true := by decide +kernel
theorem panel016 : passes (r016,r017) = true := by decide +kernel
theorem panel017 : passes (r017,r018) = true := by decide +kernel
theorem panel018 : passes (r018,r019) = true := by decide +kernel
theorem panel019 : passes (r019,r020) = true := by decide +kernel

end Aloha.Tests
