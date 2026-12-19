import OMAReductions.R_Mersenne_catalans_mersenne_conjecture_R1
import Mathlib

/-! Evaluate all 125 iterations of the fixed recurrence directly in the kernel. -/

theorem OMA.solution : OMA.R_Mersenne_catalans_mersenne_conjecture_R1.H2 := by
  unfold OMA.R_Mersenne_catalans_mersenne_conjecture_R1.H2
  decide +kernel
