import OMAReductions.R_Mersenne_catalans_mersenne_conjecture_R1
import Mathlib

/-! Lucas–Lehmer sufficiency after identifying the two recurrences. -/

theorem OMA.solution : OMA.R_Mersenne_catalans_mersenne_conjecture_R1.H1 := by
  intro p hp _ h
  apply lucas_lehmer_sufficiency p (by omega)
  refine Eq.trans ?_ h
  change LucasLehmer.sZMod p (p-2) = _
  generalize p-2 = i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl
