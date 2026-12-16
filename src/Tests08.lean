import ScalarData
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem panel080 : passes (r080,r081) = true := by decide +kernel
theorem panel081 : passes (r081,r082) = true := by decide +kernel
theorem panel082 : passes (r082,r083) = true := by decide +kernel
theorem panel083 : passes (r083,r084) = true := by decide +kernel
theorem panel084 : passes (r084,r085) = true := by decide +kernel
theorem panel085 : passes (r085,r086) = true := by decide +kernel
theorem panel086 : passes (r086,r087) = true := by decide +kernel
theorem panel087 : passes (r087,r088) = true := by decide +kernel
theorem panel088 : passes (r088,r089) = true := by decide +kernel
theorem panel089 : passes (r089,r090) = true := by decide +kernel

end Aloha.Tests
