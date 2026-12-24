import Mehiri2.FormsB
namespace Mehiri
set_option maxHeartbeats 0 in
theorem twLit2_step : twNext NN 8 twLit1 = twLit2 := by decide +kernel
end Mehiri
