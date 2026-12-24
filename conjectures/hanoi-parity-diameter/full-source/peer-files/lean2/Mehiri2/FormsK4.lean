import Mehiri2.FormsS
namespace Mehiri
set_option maxHeartbeats 0 in
theorem stepK_0_0_7 : (NF 5).le (twEnt 0 0 0 7) (stepLb 0 0 7) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_0_2_6 : (NF 5).le (twEnt 0 0 2 6) (stepLb 0 2 6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_0_0 : (NF 5).le (twEnt 0 2 0 0) (stepLb 2 0 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_1_0 : (NF 5).le (twEnt 0 2 1 0) (stepLb 2 1 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_2_7 : (NF 5).le (twEnt 0 2 2 7) (stepLb 2 2 7) = true := by decide +kernel
end Mehiri
