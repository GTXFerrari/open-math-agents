import OMAReductions.R_oeis_a177800_R1_H1_R2
-- Step oeis-a177800.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a177800.R1.H1.R2
-- Credit: @lennyRug
-- Shortened by @GTXFerrari. The whole nonprime mass is already O(√X).

open Finset ArithmeticFunction Chebyshev

theorem OMA.solution : OMA.R_oeis_a177800_R1_H1_R2.H2 := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨|C| + 1, by positivity, fun a ha X hX => ?_⟩
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hs : Real.sqrt X ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  refine le_trans ?_ ((hC X).trans (mul_le_mul (by linarith [le_abs_self C] : C ≤ |C| + 1)
    hs (by positivity) (by positivity)))
  have hp : (Icc 1 X).filter Nat.Prime = Nat.primesLE X := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩⟩
  have he : ∑ n ∈ Icc 1 X with n.Prime, ((vonMangoldt n : ℝ) : ℂ) * a n =
      ∑ p ∈ Nat.primesLE X, (Real.log p : ℝ) * a p := by
    refine sum_congr hp fun n hn => ?_
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [← he, ← eq_sub_of_add_eq' (sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime
    (fun n => ((vonMangoldt n : ℝ) : ℂ) * a n)), psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast, show Ioc 0 X = Icc 1 X by ext n; simp; omega]
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (ha i)
