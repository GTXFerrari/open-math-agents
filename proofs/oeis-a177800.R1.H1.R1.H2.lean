import OMAReductions.R_oeis_a177800_R1_H1_R1
-- Step oeis-a177800.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a177800.R1.H1.R1
-- Credit: @lennyRug
-- Shortened by @GTXFerrari. Sum by parts with a positive decreasing weight,
-- then bound the contribution from higher prime powers by w(0) (ψ(X) - θ(X)).

open Finset ArithmeticFunction Chebyshev

namespace OMA.A177800Unweight

noncomputable def f (β : ℝ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (Nat.digits 2 n).sum) * Complex.exp (2 * Real.pi * Complex.I * β * n)

noncomputable def gL (β : ℝ) (n : ℕ) : ℂ := ((vonMangoldt n : ℝ) : ℂ) * f β n

lemma norm_gL (β : ℝ) (n : ℕ) : ‖gL β n‖ = vonMangoldt n := by
  simp [gL, f, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Real.norm_of_nonneg vonMangoldt_nonneg]

noncomputable def w (i : ℕ) : ℝ := 1 / Real.log ((max i 2 : ℕ) : ℝ)

lemma log_pos (i : ℕ) : 0 < Real.log ((max i 2 : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < max i 2))

lemma w_pos (i : ℕ) : 0 < w i := one_div_pos.mpr (log_pos i)

lemma w_anti : Antitone w := by
  intro i j h
  exact one_div_le_one_div_of_le (log_pos i) (Real.log_le_log
    (by exact_mod_cast (by omega : 0 < max i 2)) (by exact_mod_cast max_le_max h (le_refl 2)))

lemma abel (β : ℝ) (X : ℕ) (B : ℝ)
    (hA : ∀ i, i ≤ X → ‖∑ n ∈ range (i + 1), gL β n‖ ≤ B) :
    ‖∑ i ∈ range (X + 1), w i • gL β i‖ ≤ w 0 * B := by
  rw [sum_range_by_parts, Nat.add_sub_cancel]
  refine (norm_sub_le _ _).trans ?_
  have h : ‖∑ i ∈ range X, (w (i + 1) - w i) • ∑ n ∈ range (i + 1), gL β n‖
      ≤ ∑ i ∈ range X, (w i - w (i + 1)) * B := by
    apply norm_sum_le_of_le
    intro i hi
    have hn := sub_nonneg.mpr (w_anti (Nat.le_succ i))
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hA i (mem_range.mp hi).le) hn
  rw [← sum_mul, sum_range_sub'] at h
  rw [norm_smul, Real.norm_of_nonneg (w_pos X).le]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hA X le_rfl) (w_pos X).le) h).trans_eq
    (by ring)

lemma split (β : ℝ) (X : ℕ) :
    ‖∑ p ∈ Nat.primesLE X, f β p‖ ≤ ‖∑ i ∈ range (X + 1), w i • gL β i‖
      + w 0 * (psi X - theta X) := by
  have hp : ∑ i ∈ range (X + 1) with i.Prime, w i • gL β i
      = ∑ p ∈ Nat.primesLE X, f β p := by
    refine sum_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    have hl := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast h.one_lt)
    rw [w, gL, max_eq_left h.two_le, vonMangoldt_apply_prime h, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hl.ne',
      Complex.ofReal_one, one_mul]
  have he : ∑ i ∈ range (X + 1) with ¬i.Prime, vonMangoldt i = psi X - theta X := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero,
      theta_eq_sum_primesLE_log, eq_sub_iff_add_eq, add_comm]
    have ht : ∑ p ∈ Nat.primesLE X, Real.log p =
        ∑ i ∈ range (X + 1) with i.Prime, vonMangoldt i :=
      sum_congr rfl fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
    rw [ht, sum_filter_add_sum_filter_not]
  have hd := sum_filter_add_sum_filter_not (range (X + 1)) Nat.Prime (fun i => w i • gL β i)
  rw [← hp, eq_sub_of_add_eq hd, ← he, mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  apply norm_sum_le_of_le
  intro i _
  rw [norm_smul, Real.norm_of_nonneg (w_pos i).le, norm_gL]
  exact mul_le_mul_of_nonneg_right (w_anti (Nat.zero_le i)) vonMangoldt_nonneg

end OMA.A177800Unweight

open OMA.A177800Unweight in
theorem OMA.solution : OMA.R_oeis_a177800_R1_H1_R1.H2 := by
  intro η C hη hC hΛ
  have hA (β : ℝ) (i : ℕ) (hi : 2 ≤ i) :
      ‖∑ n ∈ range (i + 1), gL β n‖ ≤ C * (i : ℝ) ^ (1 - η) := by
    rw [show range (i + 1) = insert 0 (Icc 1 i) by ext n; simp; omega,
      sum_insert (by simp), show gL β 0 = 0 by simp [gL], zero_add]
    simpa only [gL, f, mul_assoc] using hΛ i β hi
  rcases le_total η 1 with hη1 | hη1
  · obtain ⟨K, hK⟩ := psi_sub_theta_le_mul_sqrt
    refine ⟨w 0 * (C + |K|), mul_pos (w_pos _) (by positivity), ?_⟩
    intro X β hX
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hB (i : ℕ) (hi : i ≤ X) :
        ‖∑ n ∈ range (i + 1), gL β n‖ ≤ C * (X : ℝ) ^ (1 - η / 2) := by
      rcases lt_or_ge i 2 with h | h
      · interval_cases i <;> simp [sum_range_succ, gL] <;> positivity
      refine (hA β i h).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi : (i : ℝ) ≤ X)
        (sub_nonneg.mpr hη1)).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hs : Real.sqrt X ≤ (X : ℝ) ^ (1 - η / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [mul_assoc (w 0), add_mul C, mul_add (w 0)]
    exact (split β X).trans (add_le_add (abel β X _ hB)
      (mul_le_mul_of_nonneg_left ((hK X).trans
        (mul_le_mul (le_abs_self K) hs (by positivity) (abs_nonneg _))) (w_pos _).le))
  · -- Consecutive partial sums would bound log p uniformly over all large primes.
    exfalso
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈Real.exp (2 * C + 1)⌉₊ + 3)
    have hbound (i : ℕ) (hi : 2 ≤ i) : ‖∑ n ∈ range (i + 1), gL 0 n‖ ≤ C :=
      (hA 0 i hi).trans (mul_le_of_le_one_right hC.le
        (Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (by omega : 1 ≤ i)) (sub_nonpos.mpr hη1)))
    have h := hbound (p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega] at h
    have hn := (norm_sub_le _ _).trans (add_le_add (hbound p (by omega)) h)
    rw [sum_range_succ, add_sub_cancel_left, norm_gL, vonMangoldt_apply_prime hp] at hn
    have he : Real.exp (2 * C + 1) ≤ p :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (2 * C + 1)⌉₊ ≤ p))
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    linarith
