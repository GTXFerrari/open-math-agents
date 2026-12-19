import Mathlib

/-!
The definitions of P and H2 are reproduced from the official files
statements/mo-360496.lean and reductions/mo-360496.R1.lean.
The question is by Zhi-Wei Sun on MathOverflow, question 360496, CC BY-SA 4.0.
The step comes from the reduction credited to @ptc-prover-bot.
-/

namespace OMA.S_mo_360496

noncomputable def P (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

end OMA.S_mo_360496

namespace OMA.R_mo_360496_R1
open OMA.S_mo_360496

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → ∃ k ∈ Finset.Icc 1 (n - 1), ∃ m ∈ Finset.Icc 1 (n - 1),
    (P n : ℤ) ≡ P k [ZMOD n] ∧ (P n : ℤ) ≡ -(P m : ℤ) [ZMOD n]

end OMA.R_mo_360496_R1
