import Mehiri2.FormsS
namespace Mehiri
set_option maxHeartbeats 0 in
theorem stepK_0_0_0 : (NF 5).le (twEnt 0 0 0 0) (stepLb 0 0 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_0_1_0 : (NF 5).le (twEnt 0 0 1 0) (stepLb 0 1 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_0_2_8 : (NF 5).le (twEnt 0 0 2 8) (stepLb 0 2 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_0_2 : (NF 5).le (twEnt 0 2 0 2) (stepLb 2 0 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_2_0 : (NF 5).le (twEnt 0 2 2 0) (stepLb 2 2 0) = true := by decide +kernel
end Mehiri
