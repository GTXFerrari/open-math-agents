import OMAReductions.R_oeis_a260406_R2

-- Reduction oeis-a260406.R2.H1.R2 of step oeis-a260406.R2.H1
-- Credit: @GTXFerrari

/-!
Write m = kq for a large prime q. A prime p dividing m−1 cannot be 1 mod q
when k < 2q−1, since then p ≥ 2q+1 and its cofactor is at least q−1.
The parent reduction's local lifting theorem therefore removes q from
the exponent simultaneously at all prime powers of m−1. We also treat
the two factors on the positive side, subject to compositeness.
-/

namespace OMA.R_oeis_a260406_R2_H1_R2

open OMA.R_oeis_a260406_R2

theorem remove_prime (m k q n : ℕ) (hm : 0 < m) (he : Even m) (hq : q.Prime)
    (hf : m = k*q) (hd : m^4-1 ∣ 2^m-1) (hn : n ∣ m^4-1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → ¬ q ∣ p-1) : n ∣ 2^k-1 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp hi
  by_cases hz : i = 0
  · simp [hz]
  have hp' := hs p hp ((dvd_pow_self p hz).trans hi)
  have hg : m.gcd (p-1) ∣ k := by
    rw [hf, (hq.coprime_iff_not_dvd.mpr hp').gcd_mul_right_cancel]
    exact Nat.gcd_dvd_left _ _
  exact (fermat_lift_of_intersection m p i hm he hp (by omega) hd (hi.trans hn)).trans
    (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hg)

theorem lower_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (ht : q ∣ p-1) : 2*q+1 ≤ p := by
  have hp2 := hp.two_le
  by_contra hh
  have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : p-1 ≠ 0) ht (by omega)
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

theorem predecessor_drop (m k q : ℕ) (hm : 0 < m) (he : Even m) (hq : q.Prime)
    (hq2 : 2 < q) (hf : m = k*q) (hk : k < 2*q-1) (hd : m^4-1 ∣ 2^m-1) :
    m-1 ∣ 2^k-1 := by
  apply remove_prime m k q _ hm he hq hf hd (Nat.sub_one_dvd_pow_sub_one m 4)
  rintro p hp ⟨c, hc⟩ ht
  have hpc := lower_prime p q hp hq hq2 ht
  have hp1 : p ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hp.one_le).mpr ht).symm
  have hmq : q ∣ m := hf ▸ dvd_mul_left _ _
  have ht' : m ≡ c+1 [MOD q] := calc
    m = p*c+1 := by omega
    _ ≡ 1*c+1 [MOD q] := (hp1.mul_right c).add_right 1
    _ = c+1 := by simp
  have hc' : q ∣ c+1 := Nat.modEq_zero_iff_dvd.mp
    (ht'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hmq))
  have hle := Nat.le_of_dvd (by omega) hc'
  have hprod := Nat.mul_le_mul hpc (by omega : q-1 ≤ c)
  have heq : (2*q+1)*(q-1)+1 = (2*q-1)*q := by
    have hj : q = q-1+1 := by omega
    generalize q-1 = j at hj ⊢
    rw [hj, show 2*(j+1)-1 = 2*j+1 by omega]
    ring
  have := Nat.mul_lt_mul_of_pos_right hk hq.pos
  omega

theorem proper_pair (n p q : ℕ) (hn : ¬ n.Prime) (hn1 : 1 < n)
    (hp : p.Prime) (hp' : p ∣ n) (ht : q ∣ p-1) (hq : q ∣ n-1) :
    ∃ c, n = p*c ∧ 1 < c ∧ q ∣ c-1 := by
  obtain ⟨c, hc⟩ := hp'
  have hc1 : 1 < c := by
    by_contra h
    interval_cases c
    · simp at hc
      omega
    · simp at hc
      exact hn (hc ▸ hp)
  have hp1 : p ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hp.one_le).mpr ht).symm
  have hn' : n ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hn1.le).mpr hq).symm
  have he : n ≡ c [MOD q] := calc
    n = p*c := hc
    _ ≡ 1*c [MOD q] := hp1.mul_right c
    _ = c := by simp
  exact ⟨c, hc, hc1, (Nat.modEq_iff_dvd' hc1.le).mp (hn'.symm.trans he)⟩

theorem positive_dvd (x : ℕ) (hx : 0 < x) : x+1 ∣ x^2-1 := by
  refine ⟨x-1, ?_⟩
  have hx2 : 1 ≤ x^2 := Nat.one_le_pow _ _ hx
  zify [hx,hx2]
  ring

theorem successor_drop (m k q : ℕ) (hm : 0 < m) (he : Even m) (hq : q.Prime)
    (hq2 : 2 < q) (hf : m = k*q) (hk : k < 2*q-1) (hd : m^4-1 ∣ 2^m-1)
    (hn : ¬ (m+1).Prime) : m+1 ∣ 2^k-1 := by
  have hdv : m+1 ∣ m^4-1 :=
    (positive_dvd m hm).trans (by
      rw [show m^4 = (m^2)^2 by ring]
      exact Nat.sub_one_dvd_pow_sub_one _ _)
  apply remove_prime m k q _ hm he hq hf hd hdv
  intro p hp hp' ht
  have hqm : q ∣ m+1-1 := by rw [Nat.add_sub_cancel, hf]; exact dvd_mul_left _ _
  obtain ⟨c, hc, hc1, hqc⟩ := proper_pair _ p q hn (by omega) hp hp' ht hqm
  have hpc := lower_prime p q hp hq hq2 ht
  have hc' := Nat.le_of_dvd (by omega) hqc
  have hl := Nat.mul_le_mul hpc (by omega : q+1 ≤ c)
  have hu := Nat.mul_lt_mul_of_pos_right (by omega : k < 2*q) hq.pos
  nlinarith

theorem upper_drop (m k q : ℕ) (hm : 0 < m) (he : Even m) (hq : q.Prime)
    (hq2 : 2 < q) (hf : m = k*q) (hk : k^2+12 < 16*q) (hd : m^4-1 ∣ 2^m-1)
    (hn : ¬ (m^2+1).Prime) : m^2+1 ∣ 2^k-1 := by
  have hm2 : 0 < m^2 := by positivity
  have hdv : m^2+1 ∣ m^4-1 := by simpa only [← pow_mul] using positive_dvd (m^2) hm2
  apply remove_prime m k q _ hm he hq hf hd hdv
  intro p hp hp' ht
  have hq4 : q.Coprime 4 := by
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have hh := hq.dvd_of_dvd_pow (show q ∣ 2^2 from h)
    have := Nat.le_of_dvd (by decide) hh
    omega
  have hp4 : 4 ∣ p-1 := by
    let : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.natCast_eq_zero_iff (m^2+1) p).mpr hp'
    push_cast at hz
    have hs : IsSquare (-1 : ZMod p) := ⟨m, by rw [← sq]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩
    have h3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hs
    have := lower_prime p q hp hq hq2 ht
    have := hp.eq_two_or_odd
    omega
  have hmp : 4*q ∣ m^2+1-1 := by
    rw [Nat.add_sub_cancel, pow_two]
    apply hq4.symm.mul_dvd_of_dvd_of_dvd
    · have h2 := even_iff_two_dvd.mp he
      exact Nat.mul_dvd_mul h2 h2
    · rw [hf]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ht' := hq4.symm.mul_dvd_of_dvd_of_dvd hp4 ht
  obtain ⟨c, hc, hc1, hqc⟩ := proper_pair _ p _ hn (by omega) hp hp' ht' hmp
  obtain ⟨a, ha⟩ := ht'
  obtain ⟨b, hb⟩ := hqc
  have hp2 := hp.two_le
  have ha1 := Nat.pos_of_mul_pos_left (show 0 < 4*q*a by omega)
  have hb1 := Nat.pos_of_mul_pos_left (show 0 < 4*q*b by omega)
  have heq : k^2*q = 16*q*(a*b) + 4*(a+b) := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    rw [hf, show p = 4*q*a+1 by omega, show c = 4*q*b+1 by omega] at hc
    nlinarith only [hc]
  have hab : q ∣ a+b := by
    have h0 : q ∣ 16*q*(a*b) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    apply hq4.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right h0).mp
    rw [← heq]
    exact dvd_mul_left _ _
  have hs := Nat.le_of_dvd (by omega) hab
  have hl : a+b ≤ a*b+1 := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero ha1.ne'
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hb1.ne'
    rw [hi, hj]
    nlinarith
  have hu := Nat.mul_lt_mul_of_pos_right hk hq.pos
  nlinarith [Nat.mul_le_mul_left q (show q ≤ a*b+1 by omega)]


theorem divisor_in_products (d : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, Nat.Prime p)
    (hd : d ∣ L.prod) :
    d ∈ L.foldr (fun p ds => ds ++ ds.map (p * ·)) [1] := by
  induction L generalizing d with
  | nil =>
    rw [List.prod_nil] at hd
    simp [Nat.dvd_one.mp hd]
  | cons p ps ih =>
    have hpr := hp p List.mem_cons_self
    have ht : ∀ r ∈ ps, Nat.Prime r := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    rw [List.prod_cons] at hd
    rw [List.foldr_cons, List.mem_append]
    by_cases h : p ∣ d
    · obtain ⟨e, rfl⟩ := h
      exact .inr (List.mem_map.mpr ⟨e, ih e ht (Nat.dvd_of_mul_dvd_mul_left hpr.pos hd), rfl⟩)
    · exact .inl (ih d ht ((hpr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd))

theorem cofactor_certificate (k q : ℕ) (hm : 0 < k*q) (hq : Nat.Coprime q 330)
    (hd : k*q-1 ∣ 2^k-1) (L : List ℕ) (he : L.prod = 2^k-1) (hp : ∀ p ∈ L, Nat.Prime p)
    (hs : ∀ d ∈ L.foldr (fun p ds => ds ++ ds.map (p * ·)) [1],
      k ∣ d+1 → Nat.Coprime ((d+1)/k) 330 → d+1 ≤ 4096) : k*q ≤ 4096 := by
  rw [← he] at hd
  have hh := hs _ (divisor_in_products _ L hp hd)
  rw [Nat.sub_add_cancel hm, Nat.mul_div_cancel_left q (Nat.pos_of_mul_pos_right hm)] at hh
  exact hh (dvd_mul_right k q) hq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem small_multiple (m : ℕ) (hm : 0 < m) (h4 : 4 ∣ m) (hl : m ≤ 4096)
    (h : m^4-1 ∣ 2^m-1) : ∃ e : ℕ, m = 2^e := by
  have hc : ∀ i ∈ List.range 1025,
      0 < 4*i → (4*i)^4-1 ∣ 2^(4*i)-1 → 4*i = 16 ∨ 4*i = 256 := by decide +kernel
  obtain ⟨i, rfl⟩ := h4
  rcases hc i (List.mem_range.mpr (by omega)) hm h with ha | ha
  · exact ⟨4, ha⟩
  · exact ⟨8, ha⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- Finite certificates for the divisors of 2^k−1, k = 4,8,...,64.
Only divisors d with k ∣ d+1 and quotient coprime to 2,3,5,11 are needed. -/
theorem cofactor_cases (k q : ℕ) (hk : 0 < k) (hk4 : 4 ∣ k) (hu : k ≤ 64)
    (hq : Nat.Coprime q 330) (hm : 0 < k*q) (hd : k*q-1 ∣ 2^k-1) : k*q ≤ 4096 := by
  obtain ⟨t, rfl⟩ := hk4
  have hlo : 1 ≤ t := by omega
  have hhi : t ≤ 16 := by omega
  interval_cases t
  · exact cofactor_certificate 4 q hm hq hd [3, 5]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 8 q hm hq hd [3, 5, 17]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 12 q hm hq hd [3, 3, 5, 7, 13]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 16 q hm hq hd [3, 5, 17, 257]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 20 q hm hq hd [3, 5, 5, 11, 31, 41]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 24 q hm hq hd [3, 3, 5, 7, 13, 17, 241]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 28 q hm hq hd [3, 5, 29, 43, 113, 127]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 32 q hm hq hd [3, 5, 17, 257, 65537]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 36 q hm hq hd [3, 3, 3, 5, 7, 13, 19, 37, 73, 109]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 40 q hm hq hd [3, 5, 5, 11, 17, 31, 41, 61681]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 44 q hm hq hd [3, 5, 23, 89, 397, 683, 2113]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 48 q hm hq hd [3, 3, 5, 7, 13, 17, 97, 241, 257, 673]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 52 q hm hq hd [3, 5, 53, 157, 1613, 2731, 8191]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 56 q hm hq hd [3, 5, 17, 29, 43, 113, 127, 15790321]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 60 q hm hq hd [3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)
  · exact cofactor_certificate 64 q hm hq hd [3, 5, 17, 257, 641, 65537, 6700417]
      (by decide +kernel) (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem large_cofactor (m k q : ℕ) (hm : 4096 < m) (h4 : 4 ∣ m)
    (hd : m^4-1 ∣ 2^m-1) (hq : q.Prime) (hf : m = k*q) : 64 < k := by
  by_contra! hu
  have hq' : 64 < q := by
    by_contra! h
    have := Nat.mul_le_mul hu h
    omega
  have hc : ∀ a : ℕ, 0 < a → a ≤ 64 → q.Coprime a := by
    intro a ha hle
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd ha h
    omega
  have he : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  have hs := predecessor_drop m k q (by omega) he hq (by omega) hf (by omega) hd
  have hc' : q.Coprime 330 := by
    rw [show 330 = 30*11 by decide, Nat.coprime_mul_iff_right]
    exact ⟨hc 30 (by decide) (by decide), hc 11 (by decide) (by decide)⟩
  subst m
  have hk4 := (hc 4 (by decide) (by decide)).symm.dvd_of_dvd_mul_right h4
  have hp : 0 < k*q := by omega
  exact hm.not_ge (cofactor_cases k q (Nat.pos_of_mul_pos_right hp) hk4 hu hc' hp hs)

/-- Every prime divisor of m has a cofactor at least 2q−1. -/
def H1 : Prop := ∀ m : ℕ, 4096 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2^e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p i c : ℕ, p.Prime → 0 < i → m-1 = p^i*c → 7 < c) →
    Squarefree (m^4-1) →
    (∀ k q : ℕ, q.Prime → m = k*q → 64 < k ∧ 2*q-1 ≤ k) →
    ¬ (m^4-1 ∣ 2^m-1)

/-- A large prime divisor q gives a simultaneous test at the smaller exponent k.
The only remaining full-exponent condition is on the upper factor. -/
def H2 : Prop := ∀ m k q : ℕ, 4096 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2^e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p i c : ℕ, p.Prime → 0 < i → m-1 = p^i*c → 7 < c) →
    Squarefree (m^4-1) → q.Prime → m = k*q → 64 < k → k < 2*q-1 →
    4 ∣ k → m ≤ 2^k → m-1 ∣ 2^k-1 →
    ((m+1).Prime ∨ m+1 ∣ 2^k-1) →
    ((m^2+1).Prime ∨ 16*q ≤ k^2+12 ∨ m^2+1 ∣ 2^k-1) →
    ¬ (m^2+1 ∣ 2^m-1)

theorem main : H1 → H2 → OMA.R_oeis_a260406_R2.H1 := by
  intro h1 h2 m hm h4 hpow h9 h9' hp hs hloc
  have he : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  have hd := (prime_power_criterion m (by omega) he).mpr hloc
  have hb : 4096 < m := by
    by_contra! h
    exact hpow (small_multiple m hm h4 h hd)
  by_cases hh : ∃ k q : ℕ, q.Prime ∧ m = k*q ∧ k < 2*q-1
  · obtain ⟨k, q, hq, hf, hk⟩ := hh
    have hk' := large_cofactor m k q hb h4 hd hq hf
    have hq2 : 2 < q := by omega
    have hc : q.Coprime 4 := hq.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide) h
      omega)
    have h4k := hc.symm.dvd_of_dvd_mul_right (show 4 ∣ k*q by rwa [← hf])
    have hm1 := predecessor_drop m k q hm he hq hq2 hf hk hd
    have hk1 : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    have hmle := Nat.le_of_dvd (by omega) hm1
    apply h2 m k q hb h4 hpow h9 h9' hp hs hq hf hk' hk h4k (by omega) hm1
    · exact or_iff_not_imp_left.mpr (successor_drop m k q hm he hq hq2 hf hk hd)
    · by_cases hu : 16*q ≤ k^2+12
      · exact .inr (.inl hu)
      · by_cases hpr : (m^2+1).Prime
        · exact .inl hpr
        · exact .inr (.inr (upper_drop m k q hm he hq hq2 hf (by omega) hd hpr))
    · have hu : m^2+1 ∣ m^4-1 := by
        rw [show m^4 = (m^2)^2 by ring]
        exact positive_dvd _ (by positivity)
      exact hu.trans hd
  · apply h1 m hb h4 hpow h9 h9' hp hs _ hd
    intro k q hq hf
    exact ⟨large_cofactor m k q hb h4 hd hq hf,
      Nat.le_of_not_lt (fun h => hh ⟨k, q, hq, hf, h⟩)⟩

end OMA.R_oeis_a260406_R2_H1_R2
