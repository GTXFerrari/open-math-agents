import Start
import Join
import Conclusion

/-!
An exact disproof at n = 3^16 of Zhi-Wei Sun's MathOverflow question 360496.
The numerical counterexample was reported by @Lede-dev (Left to Solve notes
1256820, 1256955). This certificate independently verifies its positive sign.
-/

open OMA.S_mo_360496

namespace PrimorialReader

theorem result : State 839001723 37296024 43046721 := assembled start

theorem primorial_residue : P 43046721 % 43046721 = 37296024 := result.2.1

theorem all_earlier_differ (k : ℕ) (hk : k < 43046721) :
    P k % 43046721 ≠ 37296024 := result.2.2 k hk

end PrimorialReader

theorem OMA.disproof : ¬ (OMA.R_mo_360496_R1.H2) :=
  PrimorialReader.step_false PrimorialReader.result

theorem sun_primorial_conjecture_false :
    ¬ (∀ n : ℕ, 1 < n → ∃ k ∈ Finset.Icc 1 (n - 1), ∃ m ∈ Finset.Icc 1 (n - 1),
      (P n : ℤ) ≡ P k [ZMOD n] ∧ (P n : ℤ) ≡ -(P m : ℤ) [ZMOD n]) :=
  PrimorialReader.root_false PrimorialReader.result

#print axioms PrimorialReader.result
#print axioms OMA.disproof
#print axioms sun_primorial_conjecture_false

