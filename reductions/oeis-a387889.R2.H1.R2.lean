import OMAReductions.R_oeis_a387889_R2

-- Reduction oeis-a387889.R2.H1.R2 of step oeis-a387889.R2.H1
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a387889_R2_H1_R2
open OMA.S_oeis_a387889

/-- Strip a power down to a prime exponent without losing oddness. -/
theorem prime_exp {n : ℕ} (ho : Odd n) (h : PerfectPower n) :
    ∃ x p : ℕ, 3 ≤ x ∧ Odd x ∧ p.Prime ∧ n = x ^ p := by
  obtain ⟨b,e,hb,he,rfl⟩ := h
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have hk' : k ≠ 0 := by rintro rfl; simp at hk; omega
  have h : b ^ e = (b ^ k) ^ p := by rw [hk, Nat.mul_comm, pow_mul]
  have hodd := ho.of_dvd_nat (show b ^ k ∣ b ^ e by
    rw [h]; exact dvd_pow_self _ hp.ne_zero)
  refine ⟨b ^ k,p,?_,hodd,hp,h⟩
  have := Nat.le_self_pow hk' b
  rw [Nat.odd_iff] at hodd
  omega

theorem separated {x y p : ℕ} (hx : 3 ≤ x) (hp : 2 ≤ p) (hlt : x < y) :
    x ^ p + 2 < y ^ p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add, pow_add]
  have hn : 0 < x ^ k := by positivity
  have h₂ : x ^ 2 + 3 ≤ y ^ 2 := by nlinarith
  calc
    _ < (x ^ 2 + 3) * x ^ k := by nlinarith
    _ ≤ _ := Nat.mul_le_mul h₂ (Nat.pow_le_pow_left hlt.le _)

theorem exp_ne {x y p q : ℕ} (hx : 3 ≤ x) (hp : p.Prime)
    (he : x ^ p + 2 = y ^ q) : p ≠ q := by
  rintro rfl
  have hlt : x < y := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp (by omega)
  exact (separated hx hp.two_le hlt).ne he

/-- Each linear factor, even after allowing the exceptional prime,
is strictly smaller than the square root in the range in question. -/
theorem linear_step {x p : ℕ} (hx : 3 ≤ x) (hp : 3 ≤ p)
    (hi : (p * (x + 1) + 1) ^ 2 < x ^ p) :
    ((p + 1) * (x + 1) + 1) ^ 2 < x ^ (p + 1) := by
  have h : 3 * (x+1) ≤ p * (x+1) + 1 := by nlinarith
  have hm : ((p + 1) * (x + 1) + 1) ^ 2 ≤ (p * (x + 1) + 1) ^ 2 * 3 := by
    have := Nat.pow_le_pow_left (show 3 * ((p+1)*(x+1)+1) ≤
      4 * (p*(x+1)+1) by nlinarith) 2
    nlinarith [Nat.zero_le ((p * (x+1)+1)^2)]
  rw [pow_succ]
  exact lt_of_le_of_lt hm (Nat.mul_lt_mul_of_lt_of_le hi hx (by omega))

theorem linear_small {x p : ℕ} (hx : 3 ≤ x) (hp : 3 ≤ p) (ho : Odd p)
    (hbig : 2196 ≤ x ^ p) : (p * (x + 1) + 1) ^ 2 < x ^ p := by
  have grow : ∀ a : ℕ, 3 ≤ a → a ≤ p → (a * (x+1) + 1)^2 < x^a →
      (p * (x+1) + 1)^2 < x^p := by
    intro a ha hap hi
    clear hbig ho hp
    induction p, hap using Nat.le_induction with
    | base => exact hi
    | succ n hn ih => exact linear_step hx (by omega) ih
  by_cases h : 13 ≤ x
  · apply grow 3 (by decide) hp
    nlinarith [Nat.mul_le_mul_left (x ^ 2) h]
  by_cases hk : p = 3
  · subst p
    have := Nat.pow_le_pow_left (show x ≤ 12 by omega) 3
    omega
  rw [Nat.odd_iff] at ho
  by_cases h' : 5 ≤ x
  · apply grow 5 (by decide) (by omega)
    have g : 125 * x ^ 2 ≤ x ^ 5 := by
      have := Nat.mul_le_mul_right (x ^ 2) (Nat.pow_le_pow_left h' 3)
      nlinarith
    nlinarith
  by_cases hk' : p = 5
  · subst p
    have := Nat.pow_le_pow_left (show x ≤ 4 by omega) 5
    omega
  apply grow 7 (by decide) (by omega)
  interval_cases x <;> norm_num

/-- Lifting at two when the exponent is odd. -/
theorem two_lift {y q k : ℕ} (hy : 3 ≤ y) (hyo : Odd y) (hqo : Odd q)
    (h : 2 ^ k ∣ y ^ q - 1) : 2 ^ k ∣ y - 1 := by
  have hyq := Nat.le_self_pow hqo.pos.ne' y
  have h₂ : (2 : ℤ) ∣ (y : ℤ) - 1 := by
    obtain ⟨d,hd⟩ := hyo
    exact ⟨d, by rw [hd]; push_cast; ring⟩
  have ny : ¬(2 : ℤ) ∣ (y : ℤ) := by
    exact_mod_cast (show ¬2 ∣ y by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hyo)
  have nq : ¬(2 : ℤ) ∣ (q : ℤ) := by
    exact_mod_cast (show ¬2 ∣ q by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hqo)
  have hl := emultiplicity_pow_sub_pow_of_prime (by norm_num : Prime (2 : ℤ)) h₂ ny nq
  rw [one_pow] at hl
  have hi : (2 : ℤ) ^ k ∣ (y : ℤ) ^ q - 1 := by
    have := Int.natCast_dvd_natCast.mpr h
    rw [Nat.cast_sub (by omega : 1 ≤ y ^ q)] at this
    simpa using this
  rw [pow_dvd_iff_le_emultiplicity, hl, ← pow_dvd_iff_le_emultiplicity] at hi
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_sub (by omega : 1 ≤ y)]
  simpa using hi

theorem left_lift {x p r k : ℕ} (hr : r.Prime) (hro : Odd r) (hp : Odd p)
    (hd : r ∣ x + 1) (h : r ^ k ∣ x ^ p + 1) : r ^ k ∣ p * (x + 1) := by
  have nx : ¬r ∣ x := fun hx => hr.not_dvd_one ((Nat.dvd_add_iff_right hx).mpr hd)
  have hl := Nat.emultiplicity_pow_add_pow hr hro hd nx hp
  rw [one_pow] at hl
  rwa [mul_comm, pow_dvd_iff_le_emultiplicity, emultiplicity_mul hr.prime,
    ← hl, ← pow_dvd_iff_le_emultiplicity]

theorem right_lift {y q r k : ℕ} (hy : 3 ≤ y) (hr : r.Prime) (hro : Odd r)
    (hd : r ∣ y - 1) (h : r ^ k ∣ y ^ q - 1) : r ^ k ∣ q * (y - 1) := by
  have ny : ¬r ∣ y := fun hh => hr.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) hh).mp hd)
  have hl := Nat.emultiplicity_pow_sub_pow hr hro hd ny q
  rw [one_pow] at hl
  rwa [mul_comm, pow_dvd_iff_le_emultiplicity, emultiplicity_mul hr.prime,
    ← hl, ← pow_dvd_iff_le_emultiplicity]

theorem two_lift_add {x p k : ℕ} (hxo : Odd x) (hpo : Odd p)
    (h : 2 ^ k ∣ x ^ p + 1) : 2 ^ k ∣ x + 1 := by
  have he : (2 : ℤ) ∣ 1 - (-(x : ℤ)) := by
    obtain ⟨d,hd⟩ := hxo
    exact ⟨d+1, by rw [hd]; push_cast; ring⟩
  have np : ¬(2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast (show ¬2 ∣ p by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hpo)
  have hl := emultiplicity_pow_sub_pow_of_prime
    (by norm_num : Prime (2 : ℤ)) he (by norm_num) np
  rw [one_pow, hpo.neg_pow, sub_neg_eq_add, sub_neg_eq_add, add_comm (1 : ℤ), add_comm (1 : ℤ)] at hl
  have hi : (2 : ℤ) ^ k ∣ (x : ℤ) ^ p + 1 := by exact_mod_cast h
  rw [pow_dvd_iff_le_emultiplicity, hl, ← pow_dvd_iff_le_emultiplicity] at hi
  exact_mod_cast hi

theorem one_of_prime_factors {m n : ℕ} (hn : 0 < n)
    (hf : ∀ r : ℕ, r.Prime → r ∣ n → m ∣ r - 1) : m ∣ n - 1 := by
  suffices 1 ≡ n [MOD m] from (Nat.modEq_iff_dvd' hn).mp this
  induction n using Nat.recOnMul with
  | zero => omega
  | one => exact Nat.ModEq.refl _
  | prime r hr => exact (Nat.modEq_iff_dvd' hn).mpr (hf r hr (dvd_refl _))
  | mul a b ha hb =>
    have ha₀ := Nat.pos_of_mul_pos_right hn
    have hb₀ := Nat.pos_of_mul_pos_left hn
    have h₁ := ha ha₀ (fun r hr hd => hf r hr (dvd_mul_of_dvd_left hd _))
    have h₂ := hb hb₀ (fun r hr hd => hf r hr (dvd_mul_of_dvd_right hd _))
    simpa only [one_mul] using h₁.mul h₂

/-- Strip the part of n accounted for by a smaller integer t. A prime
remaining in the quotient failed to lift to t at its full multiplicity. -/
theorem residual {m n t : ℕ} (ht : 0 < t) (hlt : t < n)
    (h : ∀ r k : ℕ, r.Prime → r ∣ n → r ^ k ∣ n → ¬r ^ k ∣ t → m ∣ r - 1) :
    1 < n / n.gcd t ∧ m ∣ n / n.gcd t - 1 ∧
    ∀ r : ℕ, r.Prime → r ∣ n / n.gcd t → m ∣ r - 1 := by
  let g := n.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hprod : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hgt : 1 < n / g := by
    have hs : g ≤ t := Nat.le_of_dvd ht (Nat.gcd_dvd_right _ _)
    by_contra! hu
    have := Nat.mul_le_mul_right g hu
    rw [hprod, one_mul] at this
    omega
  have hf : ∀ r : ℕ, r.Prime → r ∣ n / g → m ∣ r - 1 := by
    intro r hr hd
    let a := g.factorization r
    have hga : r ^ a ∣ g := (hr.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl
    have hrd : r ^ (a+1) ∣ n := by
      rw [pow_succ', ← hprod]
      exact mul_dvd_mul hd hga
    apply h r (a+1) hr (hd.trans (dvd_of_mul_right_eq g hprod)) hrd
    intro ht'
    have : a + 1 ≤ a := (hr.pow_dvd_iff_le_factorization hg.ne').mp (Nat.dvd_gcd hrd ht')
    omega
  exact ⟨hgt, one_of_prime_factors (by change 0 < n / g; omega) hf, hf⟩

theorem prime_order_dvd {r p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (z : ZMod r) (h : z ^ p = 1) (hne : z ≠ 1) : p ∣ r - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact p.Prime := ⟨hp⟩
  have hz : z ≠ 0 := by
    intro he
    rw [he, zero_pow hp.ne_zero] at h
    exact zero_ne_one h
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  rwa [orderOf_eq_prime h hne] at hd


theorem left_residue {x p r k : ℕ} (hxo : Odd x) (hp : p.Prime) (hpo : Odd p)
    (hr : r.Prime) (hm : r ∣ x ^ p + 1) (hk : r ^ k ∣ x ^ p + 1)
    (hn : ¬ r ^ k ∣ p * (x + 1)) : Odd r ∧ p ∣ r - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hor : Odd r := by
    apply hr.odd_of_ne_two
    rintro rfl
    exact hn (dvd_mul_of_dvd_right (two_lift_add hxo hpo hk) _)
  have hx : ¬ r ∣ x + 1 := fun hd => hn (left_lift hr hor hpo hd hk)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  push_cast at hz
  have hxpow : (-(x : ZMod r)) ^ p = 1 := by
    rw [hpo.neg_pow]
    linear_combination -hz
  have hxne : -(x : ZMod r) ≠ 1 := by
    intro h
    apply hx
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination -h
  exact ⟨hor,prime_order_dvd hr hp _ hxpow hxne⟩

theorem right_residue {y q r k : ℕ} (hy : 3 ≤ y) (hyo : Odd y) (hq : q.Prime)
    (hqo : Odd q) (hr : r.Prime) (hm : r ∣ y ^ q - 1) (hk : r ^ k ∣ y ^ q - 1)
    (hn : ¬ r ^ k ∣ q * (y - 1)) : Odd r ∧ q ∣ r - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hor : Odd r := by
    apply hr.odd_of_ne_two
    rintro rfl
    exact hn (dvd_mul_of_dvd_right (two_lift hy hyo hqo hk) _)
  have hnd : ¬ r ∣ y - 1 := fun hd => hn (right_lift hy hr hor hd hk)
  have hyq := Nat.le_self_pow hq.ne_zero y
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  rw [Nat.cast_sub (by omega : 1 ≤ y ^ q), Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hz
  have hyne : (y : ZMod r) ≠ 1 := by
    intro h
    apply hnd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one, h, sub_self]
  exact ⟨hor,prime_order_dvd hr hq _ hz hyne⟩

theorem four_dvd {x r : ℕ} (hr : r.Prime) (hor : Odd r) (hm : r ∣ x ^ 2 + 1) :
    4 ∣ r - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  push_cast at hz
  have hn := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp
    ⟨x, by rw [← pow_two]; linear_combination -hz⟩
  rw [Nat.odd_iff] at hor
  omega

/-- For the larger square, this applies separately to its two neighbors. -/
theorem left_part {x p n : ℕ} (hxo : Odd x) (hp : p.Prime) (hpo : Odd p)
    (hd : n ∣ x ^ p + 1) (hlt : p * (x+1) < n) :
    let u := n / n.gcd (p * (x+1))
    1 < u ∧ 2 * p ∣ u - 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → 2 * p ∣ r - 1 := by
  have hpp := hp.pos
  apply residual (by positivity) hlt
  intro r k hr hm hk hn
  obtain ⟨hor,hrp⟩ := left_residue hxo hp hpo hr (hm.trans hd) (hk.trans hd) hn
  exact (Nat.coprime_two_left.mpr hpo).mul_dvd_of_dvd_of_dvd
    (by rw [Nat.odd_iff] at hor; omega) hrp

/-- For the smaller square, the order restrictions are 4 and q. -/
theorem right_part {x y q : ℕ} (hy : 3 ≤ y) (hyo : Odd y) (hq : q.Prime) (hqo : Odd q)
    (hbig : 2196 ≤ x ^ 2) (he : x ^ 2 + 2 = y ^ q) :
    let n := x ^ 2 + 1
    let u := n / n.gcd (q * (y-1))
    1 < u ∧ 4 * q ∣ u - 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → 4 * q ∣ r - 1 := by
  have hqp := hq.two_le
  have hq₃ : 3 ≤ q := by rw [Nat.odd_iff] at hqo; omega
  have hsmall := linear_small hy hq₃ hqo (by omega)
  have hlt : q * (y-1) < x ^ 2 + 1 := by
    have := Nat.le_self_pow (show 2 ≠ 0 by decide) (q * (y+1)+1)
    have := Nat.mul_le_mul_left q (show y-1 ≤ y+1 by omega)
    omega
  have hy₀ : 0 < y-1 := by omega
  apply residual (by positivity) hlt
  intro r k hr hm hk hn
  have hm' : x ^ 2 + 1 = y ^ q - 1 := by omega
  have hf := four_dvd (x := x) hr
  obtain ⟨hor,hrq⟩ := right_residue hy hyo hq hqo hr (hm' ▸ hm) (hm' ▸ hk) hn
  exact ((Nat.coprime_two_left.mpr hqo).pow_left 2).mul_dvd_of_dvd_of_dvd (hf hor hm) hrq

/-- When both exponents are odd, a whole divisor of the midpoint
survives after stripping the two linear factors and exceptional primes. -/
theorem common_part {x y p q : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hxo : Odd x) (hyo : Odd y)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hne : p ≠ q)
    (hbig : 2196 ≤ x ^ p) (he : x ^ p + 2 = y ^ q) :
    let n := x ^ p + 1
    let u := n / n.gcd (p * (x+1) * (q * (y-1)))
    1 < u ∧ 2 * p * q ∣ u - 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → 2 * p * q ∣ r - 1 := by
  have hpp := hp.two_le
  have hqp := hq.two_le
  have hp₃ : 3 ≤ p := by rw [Nat.odd_iff] at hpo; omega
  have hq₃ : 3 ≤ q := by rw [Nat.odd_iff] at hqo; omega
  have hl := linear_small hx hp₃ hpo hbig
  have hr := linear_small hy hq₃ hqo (by omega)
  have hl' : (q * (y - 1)) ^ 2 < x ^ p + 2 := by
    rw [he]
    have := Nat.mul_le_mul_left q (show y - 1 ≤ y + 1 by omega)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hr
  have hlt : p * (x + 1) * (q * (y - 1)) < x ^ p + 1 := by
    nlinarith [two_mul_le_add_sq (p * (x + 1)) (q * (y - 1))]
  have hy₀ : 0 < y - 1 := by omega
  apply residual (by positivity) hlt
  intro r k hr hm hk hn
  have hm' : x ^ p + 1 = y ^ q - 1 := by omega
  obtain ⟨hor,hrp⟩ := left_residue hxo hp hpo hr hm hk (fun h => hn (dvd_mul_of_dvd_left h _))
  obtain ⟨_,hrq⟩ := right_residue hy hyo hq hqo hr (hm' ▸ hm) (hm' ▸ hk)
    (fun h => hn (dvd_mul_of_dvd_right h _))
  have h₂ : 2 ∣ r - 1 := by rw [Nat.odd_iff] at hor; omega
  rw [mul_assoc]
  exact ((Nat.coprime_two_left.mpr hpo).mul_right
    (Nat.coprime_two_left.mpr hqo)).mul_dvd_of_dvd_of_dvd h₂
      ((Nat.coprime_primes hp hq |>.mpr hne).mul_dvd_of_dvd_of_dvd hrp hrq)

theorem square_mod {x : ℕ} (h : Odd x) : x^2 % 24 = 1 ∨ x^2 % 24 = 9 := by
  have h' := Nat.odd_iff.mp h
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0 < 24)
  set z := x % 24
  have hz : z % 2 = 1 := by unfold z; omega
  interval_cases z <;> first | decide | norm_num at hz

theorem odd_mod {x p : ℕ} (hx : Odd x) (hp : Odd p) : x^p % 24 = x % 24 := by
  have h : x^3 ≡ x [MOD 24] := by
    rw [Nat.ModEq, Nat.pow_mod]
    have h' := Nat.odd_iff.mp hx
    have := Nat.mod_lt x (by decide : 0 < 24)
    set z := x % 24
    have hz : z % 2 = 1 := by unfold z; omega
    interval_cases z <;> first | decide | norm_num at hz
  obtain ⟨k,rfl⟩ := hp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) + 1 = 2*k+1+2 by omega, pow_add]
    have ih' : x^(2*k+1) ≡ x [MOD 24] := ih
    exact ((ih'.mul_right (x^2)).trans (by rw [show x * x^2 = x^3 by ring]; exact h))

/-- A square first. The midpoint has a nontrivial divisor supported
entirely on primes congruent to 1 modulo 4q. -/
def H1 : Prop :=
  ∀ x y q : ℕ, 3 ≤ x → 3 ≤ y → Odd x → Odd y → q.Prime → Odd q →
    (y % 24 = 3 ∨ y % 24 = 11) → 2196 ≤ x ^ 2 → ¬ PerfectPower (x ^ 2 + 1) →
    let n := x ^ 2 + 1
    let u := n / n.gcd (q * (y-1))
    (1 < u ∧ 4 * q ∣ u - 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → 4 * q ∣ r - 1) →
    x ^ 2 + 2 ≠ y ^ q

/-- A square last. The two *separate* residual factors both exceed one.
In particular the two neighbors must supply distinct primes 1 modulo 2p. -/
def H2 : Prop :=
  ∀ x y p : ℕ, 3 ≤ x → 3 ≤ y → Odd x → Odd y → p.Prime → Odd p →
    (x % 24 = 7 ∨ x % 24 = 23) → 2196 ≤ x ^ p → ¬ PerfectPower (x ^ p + 1) →
    let t := p * (x+1)
    let u := (y-1) / (y-1).gcd t
    let v := (y+1) / (y+1).gcd t
    (1 < u ∧ 2 * p ∣ u - 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → 2 * p ∣ r - 1) →
    (1 < v ∧ 2 * p ∣ v - 1 ∧ ∀ r : ℕ, r.Prime → r ∣ v → 2 * p ∣ r - 1) →
    x ^ p + 1 ≠ (y+1) * (y-1)

/-- Distinct odd prime exponents. All the primes surviving the indicated
gcd simultaneously support the two orders. -/
def H3 : Prop :=
  ∀ x y p q : ℕ, 3 ≤ x → 3 ≤ y → Odd x → Odd y → p.Prime → q.Prime →
    Odd p → Odd q → p ≠ q → (x + 2) % 24 = y % 24 →
    2196 ≤ x ^ p → ¬ PerfectPower (x ^ p + 1) →
    let n := x ^ p + 1
    let u := n / n.gcd (p * (x+1) * (q * (y-1)))
    (1 < u ∧ 2 * p * q ∣ u - 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → 2 * p * q ∣ r - 1) →
    x ^ p + 2 ≠ y ^ q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387889_R2.H1 := by
  rintro h₁ h₂ h₃ s hbig ⟨ho,ho',_,hs,hs',hmid⟩
  obtain ⟨x,p,hx,hxo,hp,rfl⟩ := prime_exp ho hs
  obtain ⟨y,q,hy,hyo,hq,he⟩ := prime_exp ho' hs'
  have hnp := hmid (x ^ p + 1) (by omega) (by omega)
  have hsize : 2196 ≤ x ^ p := by omega
  have hne := exp_ne hx hp he
  by_cases hp₂ : p = 2
  · subst p
    have hqo := hq.odd_of_ne_two hne.symm
    have hm := square_mod hxo
    have hm' := odd_mod hyo hqo
    exact h₁ x y q hx hy hxo hyo hq hqo (by omega) hsize hnp
      (right_part hy hyo hq hqo hsize he) he
  have hpo := hp.odd_of_ne_two hp₂
  have hmx := odd_mod hxo hpo
  by_cases hq₂ : q = 2
  · subst q
    have hmy := square_mod hyo
    have hpp := hp.two_le
    have hp₃ : 3 ≤ p := by omega
    have hsmall := linear_small hx hp₃ hpo hsize
    have hlt : p * (x+1) + 1 < y := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have hf : x ^ p + 1 = (y+1) * (y-1) := by
      rw [← Nat.sq_sub_sq, one_pow]; omega
    have hu : y-1 ∣ x ^ p + 1 := by rw [hf]; exact dvd_mul_left _ _
    have hv : y+1 ∣ x ^ p + 1 := by rw [hf]; exact dvd_mul_right _ _
    exact h₂ x y p hx hy hxo hyo hp hpo (by omega) hsize hnp
      (left_part hxo hp hpo hu (by omega)) (left_part hxo hp hpo hv (by omega)) hf
  have hqo := hq.odd_of_ne_two hq₂
  have hmy := odd_mod hyo hqo
  exact h₃ x y p q hx hy hxo hyo hp hq hpo hqo hne (by omega) hsize hnp
    (common_part hx hy hxo hyo hp hq hpo hqo hne hsize he) he

end OMA.R_oeis_a387889_R2_H1_R2
