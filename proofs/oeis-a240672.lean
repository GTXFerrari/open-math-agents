import OMAStatements.S_oeis_a240672

-- Credit: @alireza-karimi for the original two-stage return argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db95b54ea110024ccd359a5d275d05ef0b8f7b5c/proofs/oeis-a240672.lean
-- This version simultaneously resets the argument and the factorial valuations.
namespace EvilFactorial

/-- Addition without carries at a base-power boundary. -/
private lemma split {b k x y : ℕ} (hb : 1 < b) (hx : b ^ k ∣ x) (hy : y < b ^ k) :
    (Nat.digits b (x + y)).sum = (Nat.digits b x).sum + (Nat.digits b y).sum := by
  obtain ⟨m, rfl⟩ := hx
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff hb y).mpr hy)
  rw [add_comm _ y, ← Nat.digits_append_zeroes_append_digits hb (Nat.pos_of_ne_zero hm),
    Nat.digits_base_pow_mul hb (Nat.pos_of_ne_zero hm)]
  simp [add_comm]

private def v (p n : ℕ) := n.factorial.factorization p

private lemma carry {p k x y : ℕ} (hp : p.Prime) (hx : p ^ k ∣ x) (hy : y < p ^ k) :
    v p (x + y) = v p x + v p y := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt)
  simp only [v, Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp,
    split hp.one_lt hx hy]
  have := Nat.digit_sum_le p x
  have := Nat.digit_sum_le p y
  omega

/-- A positive shift permutes the attained values once its additivity
window is large enough to contain representatives for all of them. -/
private lemma reset {G : Type} [Finite G] [AddGroup G] (f : ℕ → G)
    (step : ∀ b : ℕ, ∃ n > 0, ∀ t ≤ b, f (n + t) = f n + f t) :
    ∃ n > 0, f n = 0 := by
  classical
  let S := f '' Set.Ioi 0
  obtain ⟨s, _, inj, eq⟩ := (Set.surjOn_image f (Set.Ioi 0)).exists_subset_injOn_image_eq
  obtain ⟨b, hb⟩ := (Set.Finite.of_finite_image (Set.toFinite _) inj).bddAbove
  obtain ⟨n, hn, add⟩ := step b
  have maps : Set.MapsTo (f n + ·) S S := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := eq.symm.subset hy
    exact ⟨n + t, Nat.add_pos_left hn _, add t (hb ht)⟩
  have bij := ((Set.toFinite S).injOn_iff_bijOn_of_mapsTo maps).mp
    (add_right_injective (f n)).injOn
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := bij.surjOn (show f n ∈ S from ⟨n, hn, rfl⟩)
  exact ⟨t, ht, add_left_cancel (e.trans (add_zero _).symm)⟩

open OMA.S_oeis_a240672

private lemma simultaneous {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    ∃ n > 0, ∀ i, IsEvil (v (p i) (2 * n)) := by
  have small {t b r : ℕ} (hr : 1 < r) (ht : t ≤ b) : 2 * t < r ^ (2 * b) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 ht) (Nat.lt_pow_self hr)
  let f (n : ℕ) (i : ι) : ZMod 2 := (Nat.digits 2 (v (p i) (2 * n))).sum
  suffices ∃ n > 0, f n = 0 by
    obtain ⟨n, hn, e⟩ := this
    exact ⟨n, hn, fun i => ZMod.natCast_eq_zero_iff_even.mp (congrFun e i)⟩
  apply reset
  intro b
  let k := 2 * b
  -- First get divisibility in both bases with a single product group.
  let (i : ι) : NeZero (p i ^ k) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let g (n : ℕ) (i : ι) : ZMod (p i ^ k) × ZMod (2 ^ k) :=
    (↑(2 * n : ℕ),↑(v (p i) (2 * n)))
  obtain ⟨n, hn, e⟩ := reset g (by
    intro a
    let D := ∏ i, p i ^ (2 * a)
    refine ⟨D, Finset.prod_pos fun i _ => pow_pos (hp i).pos _, ?_⟩
    intro t ht
    funext i
    have hd : p i ^ (2 * a) ∣ 2 * D :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    simp [g, mul_add, carry (hp i) hd (small (hp i).one_lt ht)])
  refine ⟨n, hn, ?_⟩
  intro t ht
  funext i
  have hp' : p i ^ k ∣ 2 * n := (ZMod.natCast_eq_zero_iff ..).mp (congrArg Prod.fst (congrFun e i))
  have hv : 2 ^ k ∣ v (p i) (2 * n) :=
    (ZMod.natCast_eq_zero_iff ..).mp (congrArg Prod.snd (congrFun e i))
  have lt : v (p i) (2 * t) < 2 ^ k :=
    lt_of_le_of_lt ((Nat.factorization_factorial_le_div_pred (hp i) _).trans
      (Nat.div_le_self _ _)) (small (by decide) ht)
  simp only [f, Pi.add_apply, Nat.mul_add, carry (hp i) hp' (small (hp i).one_lt ht),
    split (by decide : 1 < (2 : ℕ)) hv lt, Nat.cast_add]

theorem unbounded (B : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ B < a n := by
  obtain ⟨n, hn, h⟩ := simultaneous (fun i : Fin (B + 1) => Nat.nth Nat.Prime i)
    (fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)
  refine ⟨n, hn, ?_⟩
  have endpt : ∃ i, ¬ IsEvil (v (Nat.nth Nat.Prime i) (2 * n)) := by
    obtain ⟨q, hq, l, u⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    have e : v q q = 1 := by simpa [v] using Nat.factorization_factorial_mul (n := 1) hq
    have r : v q (2 * n - q) = 0 := Nat.factorization_factorial_eq_zero_of_lt (by omega)
    have s := carry hq (by simp : q ^ 1 ∣ q) (show 2 * n - q < q ^ 1 by rw [pow_one]; omega)
    refine ⟨Nat.count Nat.Prime q, ?_⟩
    rw [Nat.add_sub_of_le u, e, r] at s
    rw [Nat.nth_count hq, s]
    unfold IsEvil
    decide
  by_contra! hle
  exact (Nat.sInf_mem (show {i | ¬ IsEvil (v (Nat.nth Nat.Prime i) (2 * n))}.Nonempty from endpt))
    (h ⟨a n, Nat.lt_succ_of_le hle⟩)

end EvilFactorial

theorem OMA.solution : type_of% @OMA.S_oeis_a240672.main := by
  exact EvilFactorial.unbounded
