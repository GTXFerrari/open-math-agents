import State

namespace PrimorialReader

open OMA.S_mo_360496

theorem no_match (result : State 839001723 37296024 43046721)
    (k : ℕ) (hk : k < 43046721) :
    ¬ ((P 43046721 : ℤ) ≡ (P k : ℤ) [ZMOD (43046721 : ℤ)]) := by
  intro h
  have hr := Int.natCast_modEq_iff (a := P 43046721) (b := P k) (n := 43046721) |>.mp h
  exact result.2.2 k hk ((show P 43046721 % 43046721 = P k % 43046721 from hr).symm.trans result.2.1)

theorem step_false (result : State 839001723 37296024 43046721) :
    ¬ OMA.R_mo_360496_R1.H2 := by
  intro h
  have hsq : ¬ Squarefree (43046721 : ℕ) := fun hs =>
    Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three (by decide)
  obtain ⟨k,hk,_,_,he,_⟩ := h 43046721 (by decide) hsq
  have hle := (Finset.mem_Icc.mp hk).2
  exact no_match result k (by omega) he

theorem root_false (result : State 839001723 37296024 43046721) :
    ¬ (∀ n : ℕ, 1 < n → ∃ k ∈ Finset.Icc 1 (n - 1), ∃ m ∈ Finset.Icc 1 (n - 1),
      (P n : ℤ) ≡ P k [ZMOD n] ∧ (P n : ℤ) ≡ -(P m : ℤ) [ZMOD n]) := by
  intro h
  exact step_false result (fun n hn _ => h n hn)

end PrimorialReader
