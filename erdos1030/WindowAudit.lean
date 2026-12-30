import RamseyWindow

/-! Audit the exact statements and the individual lemmas. -/

example : ¬ OMA.R_Erdos1030_erdos_1030_R3_H2_R1.H2 := RamseyWindow.upper_branch_impossible

#print axioms RamseyWindow.memberships
#print axioms RamseyWindow.cheap_hit
#print axioms RamseyWindow.efficient_deletion
#print axioms RamseyWindow.linear_floor
#print axioms RamseyWindow.ratio_bound
#print axioms RamseyWindow.ramsey_le
#print axioms RamseyWindow.below_ramsey
#print axioms RamseyWindow.next_diagonal
#print axioms RamseyWindow.diagonal_cap
#print axioms RamseyWindow.eventual_cap
#print axioms RamseyWindow.admissible_range
#print axioms RamseyWindow.upper_branch_impossible
#print axioms RamseyWindow.zero_bad
#print axioms RamseyWindow.lower_branch_iff
#print axioms RamseyWindow.parent_iff
