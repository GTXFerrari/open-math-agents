import OMAReductions.R_oeis_a090967_R1

-- Reduction oeis-a090967.R1.H2.R1 of step oeis-a090967.R1.H2
-- Credit: @GTXFerrari

/-!
Use exactly N Fourier samples for the even target N. Both summands are
strictly between 0 and N, so the zero residue detects the sum N without
aliasing. The major frequencies are integer grid points within Q/(qN)
of a rational a/q with 1 ≤ q ≤ Q and Q = floor(log₂ N).
The union counts each point only once.

The two estimates below are open. They are finite exponential sums,
including the wrap around zero. Their units are N² before Fourier
normalization. The unconditional upper bound for the prime-power error is 4N/7.
-/

namespace OMA.R_oeis_a090967_R1_H2_R1
open Finset ArithmeticFunction

/-- Lower bound from the small-denominator frequencies. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n →
  let N := 2 * n
  let Q := Nat.log 2 N
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let S := fun j : ℕ => ∑ x ∈ Ioo 0 N, (Λ x : ℂ) * ζ ^ (x * j)
  let major := fun j : ℕ => (List.range' 1 Q).any fun q =>
    (List.range (q + 1)).any fun a => decide (Nat.dist (q * j) (a * N) ≤ Q)
  6 / 5 * (N : ℝ) ^ 2 ≤ ∑ j ∈ range N with major j = true, (S j ^ 2).re

/-- One-sided cancellation on the complementary frequencies. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  let N := 2 * n
  let Q := Nat.log 2 N
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let S := fun j : ℕ => ∑ x ∈ Ioo 0 N, (Λ x : ℂ) * ζ ^ (x * j)
  let major := fun j : ℕ => (List.range' 1 Q).any fun q =>
    (List.range (q + 1)).any fun a => decide (Nat.dist (q * j) (a * N) ≤ Q)
  (-3) / 5 * (N : ℝ) ^ 2 ≤ ∑ j ∈ range N with ¬major j = true, (S j ^ 2).re

/-- A convenient explicit version of the linear bound for the second
Chebyshev function. The tangent at 8/3 gives log y ≤ 3√y/4. -/
lemma psi_linear {y : ℝ} (hy : 1 ≤ y) : Chebyshev.psi y ≤ 3 * y := by
  have yp : 0 < y := by linarith
  have log4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have h : Real.log (8 / 3) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have ht := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt y / (8 / 3) by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt yp.le] at ht
  have hylog : Real.log y ≤ 3 / 4 * Real.sqrt y := by linarith
  apply (Chebyshev.psi_le hy).trans
  nlinarith [Real.sq_sqrt yp.le, mul_le_mul_of_nonneg_left hylog (Real.sqrt_nonneg y)]

/-- Costa-Pereira and the linear estimate suffice at this cutoff. -/
lemma excess_le {x : ℝ} (hx : 20000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 4 * Real.sqrt x := by
  have one : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have frac (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 0 < k) (h : a ^ k ≤ x) :
      a ≤ x ^ (1 / (k : ℝ)) := by
    have kk : (k : ℝ) ≠ 0 := by positivity
    calc
      a = (a ^ k) ^ (1 / (k : ℝ)) := by
        rw [← Real.rpow_natCast_mul ha.le, mul_one_div_cancel kk, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)
  have small : 5 * x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 6 + 3⁻¹ by norm_num,
      Real.rpow_add xp]
    exact mul_le_mul_of_nonneg_right (frac 5 (by norm_num) 6 (by decide)
      (by norm_num; linarith)) (by positivity)
  have tiny : 10 * x ^ (5 : ℝ)⁻¹ ≤ Real.sqrt x := by
    calc
      _ ≤ 10 * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (by norm_num)
      _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (frac 10 (by norm_num) 4 (by decide)
          (by norm_num; linarith)) (by positivity)
      _ = _ := by rw [← Real.rpow_add xp, Real.sqrt_eq_rpow]; norm_num
  have bound (a : ℝ) (ha : 0 ≤ a) := psi_linear (Real.one_le_rpow one ha)
  have two := bound 2⁻¹ (by norm_num)
  rw [← one_div, ← Real.sqrt_eq_rpow] at two
  have cp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow] at cp
  linarith [bound 3⁻¹ (by norm_num),bound 5⁻¹ (by norm_num),Real.sqrt_nonneg x]

lemma log_at_cutoff {x : ℝ} (hx : 20000 ≤ x) :
    Real.log x ≤ Real.sqrt x / 14 := by
  have xp : 0 < x := by linarith
  have hs : 140 ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt xp.le, Real.sqrt_nonneg x]
  have h : Real.log 140 < 5 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have a := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (show (5 : ℕ) ≠ 0 by decide)
    rw [← Real.exp_nat_mul] at a
    norm_num at a
    linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 140 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt xp.le] at ht
  linarith

lemma orthogonal {N : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z N) (k : ℕ) :
    (∑ j ∈ range N, z ^ (k * j)) = if N ∣ k then (N : ℂ) else 0 := by
  simp_rw [pow_mul]
  split_ifs with h
  · simp [(hz.pow_eq_one_iff_dvd k).mpr h]
  · have eq := geom_sum_mul (z ^ k) N
    rw [← pow_mul, mul_comm k N, pow_mul, hz.pow_eq_one, one_pow, sub_self] at eq
    exact (mul_eq_zero.mp eq).resolve_right
      (sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd k).mp h))

/-- On this support, a sum divisible by N must be exactly N. -/
lemma row {N x : ℕ} (hx : x ∈ Ioo 0 N) {z : ℂ} (hz : IsPrimitiveRoot z N)
    (w : ℕ → ℝ) :
    (∑ y ∈ Ioo 0 N, ∑ j ∈ range N,
      ((w x : ℂ) * z ^ (x*j)) * ((w y : ℂ) * z ^ (y*j))) =
      (N : ℂ) * ((w x : ℂ) * w (N-x)) := by
  have h := mem_Ioo.mp hx
  have eq (y : ℕ) :
      (∑ j ∈ range N, ((w x : ℂ) * z ^ (x*j)) * ((w y : ℂ) * z ^ (y*j))) =
        ((w x : ℂ) * w y) * (if N ∣ x+y then (N : ℂ) else 0) := by
    rw [← orthogonal hz, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [add_mul, pow_add]
    ring
  simp_rw [eq]
  rw [sum_eq_single (N-x)]
  · rw [if_pos (by rw [Nat.add_sub_of_le h.2.le])]
    exact mul_comm _ _
  · intro y hy ne
    rw [if_neg, mul_zero]
    intro hd
    have := mem_Ioo.mp hy
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega
  · exact fun hn => (hn (mem_Ioo.mpr (by omega))).elim

lemma discrete_identity {N : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z N) (w : ℕ → ℝ) :
    (∑ j ∈ range N, ((∑ x ∈ Ioo 0 N, (w x : ℂ) * z ^ (x*j)) ^ 2).re) =
      N * ∑ x ∈ Ioo 0 N, w x * w (N-x) := by
  rw [← Complex.re_sum]
  have h : (∑ j ∈ range N, (∑ x ∈ Ioo 0 N, (w x : ℂ) * z ^ (x*j)) ^ 2) =
      ((N * ∑ x ∈ Ioo 0 N, w x * w (N-x) : ℝ) : ℂ) := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    push_cast
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    exact row hx hz w
  rw [h, Complex.ofReal_re]

/-- In the absence of a prime pair, charge one nonprime endpoint
and bound the other weight by log N. Reflection costs a factor two.
The resulting error is at most 4N/7. -/
lemma no_pair_bound {N : ℕ} (hn : 20000 < N)
    (no : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) :
    (∑ x ∈ Ioo 0 N, Λ x * Λ (N-x)) ≤ 4 / 7 * N := by
  let b (x : ℕ) : ℝ := if ¬x.Prime then Λ x else 0
  have bpos (x : ℕ) : 0 ≤ b x := by
    unfold b
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  have hx : (20000 : ℝ) ≤ N := by exact_mod_cast hn.le
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have weight (x : ℕ) (h : x ∈ Ioo 0 N) : Λ x ≤ Real.log N := by
    obtain ⟨a,c⟩ := mem_Ioo.mp h
    exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast c.le))
  have rev (x : ℕ) (h : x ∈ Ioo 0 N) : N-x ∈ Ioo 0 N := by
    simp only [mem_Ioo] at *
    omega
  have cost (x : ℕ) (h : x ∈ Ioo 0 N) :
      Λ x * Λ (N-x) ≤ (b x + b (N-x)) * Real.log N := by
    obtain ⟨a,c⟩ := mem_Ioo.mp h
    by_cases p : x.Prime
    · have q : ¬(N-x).Prime := fun q => no ⟨x,N-x,p,q,Nat.add_sub_of_le c.le⟩
      simp only [b,not_true_eq_false,p,if_false,q,zero_add]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (weight _ h) vonMangoldt_nonneg
    · apply (mul_le_mul_of_nonneg_left (weight _ (rev _ h)) vonMangoldt_nonneg).trans
      apply mul_le_mul_of_nonneg_right _ hlog
      exact le_add_of_le_of_nonneg (by simp [b,p]) (bpos _)
  have mirror : (∑ x ∈ Ioo 0 N, b (N-x)) = ∑ x ∈ Ioo 0 N, b x := by
    refine sum_bij (fun x _ => N-x) rev ?_ ?_ (fun _ _ => rfl)
    · intro x ax y ay e
      simp only [mem_Ioo] at ax ay
      omega
    · intro x ax
      exact ⟨N-x,rev x ax,Nat.sub_sub_self (mem_Ioo.mp ax).2.le⟩
  have total : (∑ x ∈ Ioo 0 N, b x) ≤ 4 * Real.sqrt N := by
    apply le_trans _ (excess_le hx)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    exact sum_le_sum_of_subset_of_nonneg Ioo_subset_Ioc_self (fun x _ _ => bpos x)
  calc
    _ ≤ ∑ x ∈ Ioo 0 N, (b x + b (N-x)) * Real.log N := sum_le_sum cost
    _ = ((∑ x ∈ Ioo 0 N, b x) + ∑ x ∈ Ioo 0 N, b x) * Real.log N := by
      rw [← sum_mul, sum_add_distrib, mirror]
    _ ≤ (4 * Real.sqrt N + 4 * Real.sqrt N) * (Real.sqrt N / 14) :=
      mul_le_mul (add_le_add total total) (log_at_cutoff hx) hlog (by positivity)
    _ = _ := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]

lemma budget {x A B C : ℝ} (pos : 0 < x)
    (h₁ : 6 / 5 * x^2 ≤ A) (h₂ : (-3) / 5 * x^2 ≤ B)
    (eq : A + B = x * C) (ub : C ≤ 4 / 7 * x) : False := by
  nlinarith only [h₁,h₂,eq,mul_le_mul_of_nonneg_left ub pos.le,sq_pos_of_pos pos]

lemma from_grid (N : ℕ) (big : 20000 < N)
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ N) (major : ℕ → Bool) :
    let S := fun j : ℕ => ∑ x ∈ Ioo 0 N, (Λ x : ℂ) * ζ ^ (x * j)
    6 / 5 * (N : ℝ)^2 ≤ ∑ j ∈ range N with major j = true, (S j ^ 2).re →
    (-3) / 5 * (N : ℝ)^2 ≤ ∑ j ∈ range N with ¬major j = true, (S j ^ 2).re →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  intro S low rem
  by_contra no
  have h : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine budget h low rem ?_ (no_pair_bound big no)
  exact (sum_filter_add_sum_filter_not (range N) (fun j => major j = true) (fun j => (S j ^ 2).re)).trans
    (discrete_identity prim vonMangoldt)

theorem main : H1 → H2 → OMA.R_oeis_a090967_R1.H2 := by
  intro h₁ h₂ n hn
  let N := 2 * n
  have big : 20000 < N := by dsimp [N]; omega
  have pos : 0 < N := by omega
  let Q := Nat.log 2 N
  let major := fun j : ℕ => (List.range' 1 Q).any fun q =>
    (List.range (q + 1)).any fun a => decide (Nat.dist (q * j) (a * N) ≤ Q)
  exact from_grid N big (Complex.isPrimitiveRoot_exp N pos.ne') major (h₁ n hn) (h₂ n hn)

end OMA.R_oeis_a090967_R1_H2_R1
