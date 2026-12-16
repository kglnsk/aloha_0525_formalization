import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel050 : passes (r050,r051) = true := by decide +kernel
theorem panel051 : passes (r051,r052) = true := by decide +kernel
theorem panel052 : passes (r052,r053) = true := by decide +kernel
theorem panel053 : passes (r053,r054) = true := by decide +kernel
theorem panel054 : passes (r054,r055) = true := by decide +kernel
theorem panel055 : passes (r055,r056) = true := by decide +kernel
theorem panel056 : passes (r056,r057) = true := by decide +kernel
theorem panel057 : passes (r057,r058) = true := by decide +kernel
theorem panel058 : passes (r058,r059) = true := by decide +kernel
theorem panel059 : passes (r059,r060) = true := by decide +kernel

end Aloha.Tests
