import RamseyConsequences

/-! Recheck the negation against the original imported hypothesis. -/

theorem OMA.disproof : ¬ (OMA.R_Erdos1030_erdos_1030_R3_H2_R1.H2) :=
  RamseyWindow.upper_branch_impossible

#print axioms OMA.disproof
#print axioms RamseyWindow.isNClique_map_of_comap
#print axioms RamseyWindow.neighborhood_bound
#print axioms RamseyWindow.recursion
#print axioms RamseyWindow.diagonal_violation
#print axioms RamseyWindow.diagonal_obstruction
