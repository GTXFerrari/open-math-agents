import OMAReductions.R_Bugeaud01_problem_10_2_R1

-- Reduction Bugeaud01.problem_10_2.R1.H2.R2 of step Bugeaud01.problem_10_2.R1.H2
-- Credit: @GTXFerrari

/-!
# Exact rational tests for the dyadic maximum problem

In a block [n,2n] put t = sum of 1/i! through i = 6n+1. Then
2 ≤ t ≤ 3 and |exp k − t^k| ≤ 4^(-n) for every k in the block.
For an integer sequence u on the block, bound just its terminal discrepancy
|t^(2n) − u(2n)| and its one-step remainders |t u(k) − u(k+1)|.
A common upper bound c propagates backwards with no loss because t ≥ 2.
When c < 1/2, the terminal value and each predecessor are unique. Thus for
each n the hypotheses require only one rational power and n rounded divisions,
stopping if a remainder is too large.

The two open hypotheses are exponential estimates, one for the terminal
discrepancy and one for the one-step remainders, whenever both are uniformly
small. Their windows and rates are independent. There are no real-valued powers,
logarithms, or transcendental constants in these estimates. The converse
rationalGapNecessary shows that their conjunction is equivalent to the
original block condition. No distribution law for the powers of e is assumed.
-/

open Filter Finset
open scoped Topology Classical

namespace OMA.R_Bugeaud01_problem_10_2_R1_H2_R2

/-- The factorial cutoff is uniform and explicit, including at n = 0. -/
lemma approximateBase (n : ℕ) :
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 ∧
      |Real.exp 1 - (t : ℝ)| ≤ (1 / 64 : ℝ) ^ n := by
  let N := 6 * n + 2
  let t := ∑ i ∈ range N, (1 : ℚ) / i.factorial
  have hc : (t : ℝ) = ∑ i ∈ range N, (1 : ℝ) ^ i / i.factorial := by simp [t]
  have hl : 2 ≤ (t : ℝ) := by
    rw [hc]
    have h : range 2 ⊆ range N := range_mono (by unfold N; omega)
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (1 : ℝ) ^ i / i.factorial)
      h (fun _ _ _ => by positivity)
    norm_num [sum_range_succ] at hh
    simpa only [one_pow, one_div] using hh
  have hu : (t : ℝ) ≤ 3 := by
    rw [hc]
    exact (Real.sum_le_exp_of_nonneg zero_le_one _).trans (by linarith [Real.exp_one_lt_d9])
  refine ⟨hl, hu, ?_⟩
  change |Real.exp 1 - (t : ℝ)| ≤ _
  rw [hc]
  have hn : 0 < N := by unfold N; omega
  have hf : 2 * (64 : ℝ) ^ n ≤ (N.factorial : ℝ) := by
    have hb := Nat.factorial_mul_pow_le_factorial (m := 1) (n := 6 * n + 1)
    rw [show 1 + (6 * n + 1) = N by unfold N; omega] at hb
    rw [Nat.factorial_one, one_mul, pow_succ, pow_mul, mul_comm] at hb
    exact_mod_cast hb
  have ht := Real.exp_bound (x := 1) (by norm_num) hn
  rw [abs_one, one_pow, one_mul] at ht
  refine ht.trans ?_
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (N : ℝ) by positivity),
    mul_le_mul_of_nonneg_right hN (show 0 ≤ (64 : ℝ) ^ n by positivity)]

private lemma powerPerturbation {x y E : ℝ} (hx : |x| ≤ 4)
    (hy : |y| ≤ 3) (he : |x - y| ≤ E) (k : ℕ) :
    |x ^ k - y ^ k| ≤ 4 ^ k * E := by
  have hn := (abs_nonneg _).trans he
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [show x ^ (k+1) - y ^ (k+1) = x ^ k * (x - y) + (x ^ k - y ^ k) * y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_pow]
    calc
      _ ≤ 4 ^ k * E + (4 ^ k * E) * 3 := add_le_add
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) he (abs_nonneg _) (by positivity))
        (mul_le_mul ih hy (abs_nonneg _) (by positivity))
      _ = _ := by ring

lemma approximateBlock (n : ℕ) :
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 ∧
      ∀ k : ℕ, k ≤ 2 * n → |Real.exp k - (t : ℝ) ^ k| ≤ (1 / 4 : ℝ) ^ n := by
  let t := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
  obtain ⟨hl, hu, he⟩ := approximateBase n
  refine ⟨hl, hu, ?_⟩
  intro k hk
  have ht : |(t : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith, hu⟩
  have h : |Real.exp 1| ≤ 4 := by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  have hpow := powerPerturbation h ht he k
  rw [← Real.exp_nat_mul, mul_one] at hpow
  apply hpow.trans
  calc
    _ ≤ (4 : ℝ) ^ (2 * n) * (1 / 64 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = _ := by rw [pow_mul, ← mul_pow]; norm_num

/-- Multiplication by t on consecutive terms is expansive. Starting from the
right endpoint gives a bound independent of the number of divisions. -/
lemma contractBlock {n : ℕ} {t c : ℝ} (ht : 2 ≤ t) (hc : 0 ≤ c)
    (u : ℕ → ℤ) (hseed : |t ^ (2 * n) - u (2 * n)| ≤ c)
    (hstep : ∀ k : ℕ, n ≤ k → k < 2 * n → |t * u k - u (k+1)| ≤ c) :
    ∀ k : ℕ, n ≤ k → k ≤ 2 * n → |t ^ k - u k| ≤ c := by
  intro k hlow hhigh
  revert hlow
  induction hhigh using Nat.decreasingInduction with
  | self => exact fun _ => hseed
  | of_succ k hk ih =>
    intro hnk
    have hh := ih (by omega)
    have ha : |t * (t ^ k - u k)| ≤ c + c := by
      rw [show t * (t ^ k - u k) = (t ^ (k + 1) - u (k+1)) - (t * u k - u (k+1)) by ring]
      exact (abs_sub _ _).trans (add_le_add hh (hstep k hnk hk))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)] at ha
    nlinarith [abs_nonneg (t ^ k - (u k : ℝ))]

private lemma small_unique {x : ℝ} {z : ℤ} (h : |x - z| < 1 / 2) :
    round x = z := by
  rw [round_eq_iff, Set.mem_Ico]
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  constructor <;> linarith

/-- A small witness is forced, including the predecessor at every step. -/
lemma recoverPath {n : ℕ} {t c : ℝ} (ht : 2 ≤ t) (hc : 0 ≤ c) (hhalf : c < 1 / 2)
    (u : ℕ → ℤ) (hseed : |t ^ (2 * n) - u (2 * n)| ≤ c)
    (hstep : ∀ k : ℕ, n ≤ k → k < 2 * n → |t * u k - u (k+1)| ≤ c) :
    (∀ k : ℕ, n ≤ k → k ≤ 2 * n → round (t ^ k) = u k) ∧
    (∀ k : ℕ, n ≤ k → k < 2 * n → round ((u (k+1) : ℝ) / t) = u k) := by
  constructor
  · intro k hl hh
    exact small_unique (lt_of_le_of_lt (contractBlock ht hc u hseed hstep k hl hh) hhalf)
  · intro k hl hh
    have hp : 0 < t := by linarith
    apply small_unique
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_sub_comm]
    linarith [hstep k hl hh]

private lemma forwardStep {t c : ℝ} {u : ℕ → ℤ} {k : ℕ}
    (ht : |t| ≤ 3) (h0 : |t ^ k - u k| ≤ c)
    (h1 : |t ^ (k+1) - u (k+1)| ≤ c) :
    |t * u k - u (k+1)| ≤ 4 * c := by
  have h := abs_add_le (t * ((u k : ℝ) - t ^ k)) (t ^ (k+1) - u (k+1))
  rw [show t * ((u k : ℝ) - t ^ k) + (t ^ (k+1) - u (k+1)) = t * u k - u (k+1) by ring,
      abs_mul, abs_sub_comm (u k : ℝ)] at h
  exact h.trans (by nlinarith [abs_nonneg (t ^ k - (u k : ℝ))])

private lemma absorbConstant {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * x ^ n ≤ y ^ n := by
  have hy : 0 < y := hx.trans_lt hxy
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hy.le)
    ((div_lt_one hy).mpr hxy)
  have ht' : Tendsto (fun n : ℕ => K * (x / y) ^ n) atTop (𝓝 0) := by
    simpa using ht.const_mul K
  filter_upwards [ht'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n h
  change K * (x / y) ^ n < 1 at h
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at h
  exact h.le

private lemma roundedClose {x y B T : ℝ} (h : |x - round x| ≤ B) (hx : |x - y| ≤ T) :
    |y - round x| ≤ B + T := by
  rw [add_comm]
  exact (abs_sub_le _ x _).trans (add_le_add (by rwa [abs_sub_comm]) h)

private lemma closeToSome {x y T c : ℝ} {z : ℤ}
    (hx : |x - y| ≤ T) (hy : |y - z| ≤ c) :
    |x - round x| ≤ c + T := by
  apply (round_le x z).trans
  rw [add_comm]
  exact (abs_sub_le _ y _).trans (add_le_add hx hy)

private lemma blockFacts {n : ℕ} (hn : 1 ≤ n) :
    let B := (Icc n (2 * n)).sup' ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))
    0 < B ∧ B ≤ 1 / 2 ∧
    ∀ k : ℕ, n ≤ k → k ≤ 2 * n → |Real.exp k - round (Real.exp k)| ≤ B := by
  let I := Icc n (2 * n)
  have hmem : n ∈ I := mem_Icc.mpr ⟨le_rfl, by omega⟩
  let f (k : ℕ) := distToNearestInt (Real.exp k)
  refine ⟨(OMA.R_Bugeaud01_problem_10_2_R1.distToNearestInt_exp_pos hn).trans_le
    (le_sup' f hmem), ?_, ?_⟩
  · exact sup'_le _ _ fun k _ => abs_sub_round _
  · intro k hl hh
    exact le_sup' f (mem_Icc.mpr ⟨hl, hh⟩)

private lemma pathsToBlock {n : ℕ} {c : ℚ} (hc : 0 ≤ c) (u : ℕ → ℤ) :
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    let B := (Icc n (2 * n)).sup' ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))
    |t ^ (2 * n) - u (2 * n)| ≤ c →
    (∀ k : ℕ, n ≤ k → k < 2 * n → |t * u k - u (k+1)| ≤ c) →
    B ≤ (c : ℝ) + (1 / 4 : ℝ) ^ n := by
  intro t B he hs
  obtain ⟨ht, _, hpow⟩ := approximateBlock n
  have h0 : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hend : |(t : ℝ) ^ (2 * n) - u (2 * n)| ≤ (c : ℝ) := by exact_mod_cast he
  have hstep (k : ℕ) (hl : n ≤ k) (hh : k < 2 * n) :
      |(t : ℝ) * u k - u (k+1)| ≤ (c : ℝ) := by exact_mod_cast hs k hl hh
  apply sup'_le
  intro k hk
  obtain ⟨hl, hh⟩ := mem_Icc.mp hk
  exact closeToSome (hpow k hh) (contractBlock ht h0 u hend hstep k hl hh)

private lemma blockToPath {n : ℕ} (hn : 1 ≤ n) :
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    let B := (Icc n (2 * n)).sup' ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))
    let C := 4 * (B + (1 / 4 : ℝ) ^ n)
    let u := fun k : ℕ => round (Real.exp k)
    |(t : ℝ) ^ (2 * n) - u (2 * n)| ≤ C ∧
    ∀ k : ℕ, n ≤ k → k < 2 * n → |(t : ℝ) * u k - u (k+1)| ≤ C := by
  intro t B C u
  obtain ⟨ht, hu, hpow⟩ := approximateBlock n
  obtain ⟨hp, _, hf⟩ := blockFacts hn
  have he (k) (hl : n ≤ k) (hh : k ≤ 2 * n) :
      |(t : ℝ) ^ k - u k| ≤ B + (1 / 4 : ℝ) ^ n :=
    roundedClose (hf k hl hh) (hpow k hh)
  have ht' : |(t : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith, hu⟩
  constructor
  · apply (he (2*n) (by omega) le_rfl).trans
    have h : 0 < B := hp
    unfold C
    linarith [show 0 < (1 / 4 : ℝ) ^ n by positivity]
  · intro k hl hh
    exact forwardStep ht' (he k hl hh.le) (he (k+1) (by omega) hh)

private lemma blockGap {B c q : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hp : 0 < B) (hu : B ≤ 1 / 2)
    (h : B < c → B ≤ q ^ n) :
    min c (-Real.log q) ≤ B + (-Real.log B) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hc : B < c
  · have hlog := Real.log_le_log hp (h hc)
    rw [Real.log_pow] at hlog
    have hh : -Real.log q ≤ -Real.log B / (n : ℝ) := by
      rw [le_div_iff₀ hn']
      linarith
    exact (min_le_right _ _).trans (hh.trans (le_add_of_nonneg_left hp.le))
  · have hh := Real.log_nonpos hp.le (by linarith : B ≤ 1)
    exact (min_le_left _ _).trans ((le_of_not_gt hc).trans
      (le_add_of_nonneg_right (div_nonneg (neg_nonneg.mpr hh) hn'.le)))

/-- A uniform gap for the terminal residual and the adjacent remainders
    implies the required gap for the real block maximum. -/
lemma ofRationalGap {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (h1 : q < 1)
    (h : ∀ᶠ n : ℕ in atTop,
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    ∀ u : ℕ → ℤ, |t ^ (2*n) - u (2*n)| ≤ c →
      (∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ c) →
      |t ^ (2*n) - u (2*n)| ≤ q ^ n ∧
      ∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ q ^ n) :
    OMA.R_Bugeaud01_problem_10_2_R1.H2 := by
  let s : ℝ := max (q : ℝ) (1 / 4)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (q : ℝ) < 1 := by exact_mod_cast h1
  have hs0 : 0 < s := lt_of_lt_of_le hq0 (le_max_left _ _)
  have hs1 : s < 1 := max_lt hq1 (by norm_num)
  obtain ⟨r, hsr, hr⟩ := exists_between hs1
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast hc
  have hsm := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  have hc8 : 0 < (c : ℝ) / 8 := by positivity
  refine ⟨min ((c : ℝ) / 8) (-Real.log r), lt_min hc8
    (neg_pos.mpr (Real.log_neg (hs0.trans hsr) hr)), ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ), hsm.eventually (gt_mem_nhds hc8),
    absorbConstant hs0.le hsr 2] with n hpath hn ht hdec
  let B := (Icc n (2 * n)).sup' ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))
  let t := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
  let u (k : ℕ) := round (Real.exp k)
  obtain ⟨hp, hu, _⟩ := blockFacts hn
  apply blockGap hn hp hu
  intro hl
  obtain ⟨he, hs⟩ := blockToPath hn
  have hC : 4 * (B + (1 / 4 : ℝ) ^ n) ≤ (c : ℝ) := by
    change (1 / 4 : ℝ) ^ n < (c : ℝ) / 8 at ht
    change B < (c : ℝ) / 8 at hl
    linarith
  have h0 : |t ^ (2*n) - u (2*n)| ≤ c := by
    have h0' : |(t : ℝ) ^ (2*n) - u (2*n)| ≤ (c : ℝ) := he.trans hC
    exact_mod_cast h0'
  have hst (k : ℕ) (hk : n ≤ k) (hk' : k < 2*n) : |t * u k - u (k+1)| ≤ c := by
    have hst' : |(t : ℝ) * u k - u (k+1)| ≤ (c : ℝ) := (hs k hk hk').trans hC
    exact_mod_cast hst'
  obtain ⟨hE, hS⟩ := hpath u h0 hst
  have hB := pathsToBlock (n := n) (pow_nonneg hq.le n) u hE hS
  rw [Rat.cast_pow] at hB
  apply hB.trans
  have hq' : (q : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ hq0.le (le_max_left _ _) n
  have ht' : (1 / 4 : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ (by norm_num) (le_max_right _ _) n
  linarith

private lemma sharpenPath {n : ℕ} (hn : 1 ≤ n) {c : ℚ} (hc : 0 < c) (hhalf : c < 1/2)
    (u : ℕ → ℤ) :
    let t := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    let B := (Icc n (2 * n)).sup' ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))
    let C := 4 * (B + (1 / 4 : ℝ) ^ n)
    |t ^ (2*n) - u (2*n)| ≤ c →
    (∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ c) →
    |(t : ℝ) ^ (2 * n) - u (2*n)| ≤ C ∧
    ∀ k : ℕ, n ≤ k → k < 2*n → |(t : ℝ) * u k - u (k+1)| ≤ C := by
  intro t B C hseed hstep
  obtain ⟨hl, hu, hpow⟩ := approximateBlock n
  have h0 : 0 < (c : ℝ) := by exact_mod_cast hc
  have h1 : (c : ℝ) < 1/2 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hhalf
  have he : |(t : ℝ) ^ (2*n) - u (2*n)| ≤ (c : ℝ) := by exact_mod_cast hseed
  have hs (j : ℕ) (hj : n ≤ j) (hj' : j < 2*n) :
      |(t : ℝ) * u j - u (j+1)| ≤ (c : ℝ) := by exact_mod_cast hstep j hj hj'
  have hh := (recoverPath hl h0.le h1 u he hs).1
  obtain ⟨hp, _, hf⟩ := blockFacts hn
  have ht : |(t : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith, hu⟩
  have hg (k : ℕ) (hkl : n ≤ k) (hkh : k ≤ 2*n) :
      |(t : ℝ) ^ k - u k| ≤ B + (1 / 4 : ℝ) ^ n := by
    rw [← hh k hkl hkh]
    exact (round_le _ _).trans (roundedClose (hf k hkl hkh) (hpow k hkh))
  constructor
  · apply (hg _ (by omega) le_rfl).trans
    have : 0 < B := hp
    unfold C
    linarith [show 0 < (1 / 4 : ℝ) ^ n by positivity]
  · intro k hkl hkh
    exact forwardStep ht (hg k hkl hkh.le) (hg (k+1) (by omega) hkh)

/-- The converse shows that the two estimates together do not strengthen
the block problem. Every sufficiently small integer path is considered. -/
theorem rationalGapNecessary (h : OMA.R_Bugeaud01_problem_10_2_R1.H2) :
    ∃ c q : ℚ, 0 < c ∧ c < 1 / 2 ∧ 0 < q ∧ q < 1 ∧
    ∀ᶠ n : ℕ in atTop,
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    ∀ u : ℕ → ℤ, |t ^ (2*n) - u (2*n)| ≤ c →
      (∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ c) →
      |t ^ (2*n) - u (2*n)| ≤ q ^ n ∧
      ∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ q ^ n := by
  obtain ⟨δ, hδ, hev⟩ := h
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 2) (δ / 4) by
    exact lt_min (by norm_num) (by positivity))
  obtain ⟨hh, hsmall⟩ := lt_min_iff.mp hc'
  have hc0 : 0 < c := by exact_mod_cast hc
  have hc1 : c < 1 / 2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa using hh
  let s : ℝ := max (1 / 4) (Real.exp (-(δ / 2)))
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_left _ _)
  have hs1 : s < 1 := max_lt (by norm_num) (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hs1
  have hq0 : (0 : ℝ) < q := hs0.trans hq
  refine ⟨c, q, hc0, hc1, by exact_mod_cast hq0, by exact_mod_cast hq', ?_⟩
  have hsm := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ),
    hsm.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity)),
    absorbConstant hs0.le hq 8] with n hgap hn ht hr
  intro t u he hs
  let B := (Icc n (2 * n)).sup' ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => distToNearestInt (Real.exp k))
  have hB : B ≤ (c : ℝ) + (1 / 4 : ℝ) ^ n := pathsToBlock hc0.le u he hs
  have hp : 0 < B := (blockFacts hn).1
  change δ ≤ B + -Real.log B / (n : ℝ) at hgap
  change (1 / 4 : ℝ) ^ n < δ / 4 at ht
  have hlog : δ / 2 ≤ -Real.log B / (n : ℝ) := by linarith
  rw [le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn)] at hlog
  have hb' : B ≤ Real.exp (-(δ / 2)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp hp]
    linarith
  have hb : B ≤ s ^ n :=
    hb'.trans (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _)
  have hτ : (1 / 4 : ℝ) ^ n ≤ s ^ n :=
    pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _
  have hbound : 4 * (B + (1 / 4 : ℝ) ^ n) ≤ (q : ℝ) ^ n := by linarith
  obtain ⟨hend, hsteps⟩ := sharpenPath hn hc0 hc1 u he hs
  constructor
  · have : |(t : ℝ) ^ (2*n) - u (2*n)| ≤ (q : ℝ) ^ n := hend.trans hbound
    exact_mod_cast this
  · intro k hl hu
    have : |(t : ℝ) * u k - u (k+1)| ≤ (q : ℝ) ^ n := (hsteps k hl hu).trans hbound
    exact_mod_cast this

/-- Endpoint estimate for integer paths whose terminal error and
    consecutive remainders are all in a fixed small window. -/
def H1 : Prop :=
  ∃ c q : ℚ, 0 < c ∧ c < 1 / 2 ∧ 0 < q ∧ q < 1 ∧
    ∀ᶠ n : ℕ in atTop,
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    ∀ u : ℕ → ℤ, |t ^ (2*n) - u (2*n)| ≤ c →
      (∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ c) →
      |t ^ (2*n) - u (2*n)| ≤ q ^ n

/-- Uniform estimate for the consecutive remainders. Neither the window
    nor the exponential rate needs to be the same as for the endpoint. -/
def H2 : Prop :=
  ∃ c q : ℚ, 0 < c ∧ c < 1 / 2 ∧ 0 < q ∧ q < 1 ∧
    ∀ᶠ n : ℕ in atTop,
    let t : ℚ := ∑ i ∈ range (6 * n + 2), (1 : ℚ) / i.factorial
    ∀ u : ℕ → ℤ, |t ^ (2*n) - u (2*n)| ≤ c →
      (∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ c) →
      ∀ k : ℕ, n ≤ k → k < 2*n → |t * u k - u (k+1)| ≤ q ^ n

theorem main : H1 → H2 → OMA.R_Bugeaud01_problem_10_2_R1.H2 := by
  rintro ⟨c, q, hc, _, hq, hq', he⟩ ⟨d, r, hd, _, hr, hr', hs⟩
  apply ofRationalGap (lt_min hc hd) (lt_of_lt_of_le hq (le_max_left q r)) (max_lt hq' hr')
  filter_upwards [he, hs] with n hn hn'
  intro t u hu hv
  have hA := hn u (hu.trans (min_le_left _ _))
    (fun k hl hh => (hv k hl hh).trans (min_le_left _ _))
  have hB := hn' u (hu.trans (min_le_right _ _))
    (fun k hl hh => (hv k hl hh).trans (min_le_right _ _))
  refine ⟨hA.trans (pow_le_pow_left₀ hq.le (le_max_left _ _) n), ?_⟩
  intro k hl hh
  exact (hB k hl hh).trans (pow_le_pow_left₀ hr.le (le_max_right _ _) n)

end OMA.R_Bugeaud01_problem_10_2_R1_H2_R2
