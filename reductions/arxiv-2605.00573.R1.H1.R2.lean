import OMAReductions.R_arxiv_2605_00573_R1

-- Reduction arxiv-2605.00573.R1.H1.R2 of step arxiv-2605.00573.R1.H1
-- Credit: @GTXFerrari

/-!
# Perfect cuboids and pairs of right triangles of the same squarefree area

Let x ≤ y ≤ z be the edges, b and c the diagonals through z and d the space
diagonal. Put R = b+c-d-z, A = (d-z+b-c)/R and B = (d-z+c-b)/R. The equation
b²+c² = d²+z² forces R > 0 and
  (2x/R)² = B(A²-1),   (2y/R)² = A(B²-1),   4z/R = AB-A-B-1.
The missing face test is exactly that (A+B)(AB-1) is square.
The two size constraints in the hypotheses come from z being largest.

Let k be the squarefree representative of AB. Then kA(A²-1) and kB(B²-1)
are squares, giving rational right triangles of area k. Conversely the
three initial square tests recover the first two faces and space diagonal.
The last square would give all seven lengths over the rationals. The inverse
construction is checked in testsToBox.

Fermat and Genocchi descent remove k = 1, 2, primes 3 mod 8 and doubles of
primes 5 mod 8. The remaining odd and even area tests are open. These
sufficient conditions concern all rational cuboids, with no converse
parametrization of those cuboids by Master-Hits needed.
-/

namespace OMA.R_arxiv_2605_00573_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/proofs/BealConjecture.beal_conjecture.R2.H1.R2.H1.lean#L5331-L5379 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/proofs/BealConjecture.beal_conjecture.R2.H1.R2.H1.lean#L5579-L6050 (via LTS Wiki)
-- Adapted there from FermatTriangle.lean and Genocchi.lean, Apache-2.0
-- https://github.com/yachi/lean-playground/tree/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid
-- The rational congruent number condition is expanded here to keep the lemmas standalone.

namespace FermatTriangle
/- ### Coprime factors of a square are squares -/

/-- If `a b = c²` with `a, b` coprime and `a > 0`, then `a` is the square of a positive integer. -/
theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

/-- If `a b = c²` with `a, b` coprime and positive, then both are squares. -/
theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

/- ### Coprimality of `m, n, m - n, m + n` -/

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

/-- For coprime `m, n` of opposite parity, `m - n` and `m + n` are coprime. -/
theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

/-- Coprime `u + v` and `u - v` force coprime `u` and `v`. -/
theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

/- ### Splitting `p w²` among coprime factors -/

/-- If `a b = p w²` with `a, b` coprime and positive and `p > 0` prime, then one of `a, b` is
`p` times a square and the other is a square. -/
theorem sq_split {p a b w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hab : IsCoprime a b) (ha : 0 < a)
    (hb : 0 < b) (h : a * b = p * w ^ 2) :
    (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = p * A ^ 2 ∧ b = B ^ 2) ∨
      (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = A ^ 2 ∧ b = p * B ^ 2) := by
  rcases hp.dvd_or_dvd (⟨w ^ 2, h⟩ : p ∣ a * b) with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have ha' : 0 < a' := pos_of_mul_pos_right ha hp0.le
    have h' : a' * b = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_left_right) h' ha' hb
    exact Or.inl ⟨A, B, hA, hB, rfl, rfl⟩
  · have hb' : 0 < b' := pos_of_mul_pos_right hb hp0.le
    have h' : a * b' = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_right_right) h' ha hb'
    exact Or.inr ⟨A, B, hA, hB, rfl, rfl⟩

/-- Four pairwise coprime positive factors with product `p w²`: `p` divides exactly one of them,
that one is `p` times a square, and the other three are squares. -/
theorem four_factor {p F₁ F₂ F₃ F₄ w : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h12 : IsCoprime F₁ F₂) (h13 : IsCoprime F₁ F₃) (h14 : IsCoprime F₁ F₄)
    (h23 : IsCoprime F₂ F₃) (h24 : IsCoprime F₂ F₄) (h34 : IsCoprime F₃ F₄)
    (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃) (h4 : 0 < F₄)
    (h : F₁ * F₂ * F₃ * F₄ = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((F₁ = p * A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = p * B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = p * C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = p * D ^ 2)) := by
  have hc1 : IsCoprime F₁ (F₂ * (F₃ * F₄)) := h12.mul_right (h13.mul_right h14)
  have hc2 : IsCoprime F₂ (F₃ * F₄) := h23.mul_right h24
  rcases sq_split hp hp0 hc1 h1 (by positivity)
      (by rw [← h]; ring : F₁ * (F₂ * (F₃ * F₄)) = p * w ^ 2) with
    ⟨A, R, hA, -, rfl, hR⟩ | ⟨A, R, hA, -, rfl, hR⟩
  · -- `p ∣ F₁`: the rest is a square
    obtain ⟨B, S, hB, -, rfl, hS⟩ :=
      exists_sq_sq_eq_of_isCoprime hc2 hR h2 (by positivity)
    obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
    exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · rcases sq_split hp hp0 hc2 h2 (by positivity) hR with
      ⟨B, S, hB, -, rfl, hS⟩ | ⟨B, S, hB, -, rfl, hS⟩
    · obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
      exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rcases sq_split hp hp0 h34 h3 h4 hS with
        ⟨C, D, hC, hD, rfl, rfl⟩ | ⟨C, D, hC, hD, rfl, rfl⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

/- ### Non-squares modulo `p` -/

/-- If `c` is not a square mod `p` and `p ∣ x² − c y²`, then `p` divides `x` and `y`. -/
theorem dvd_of_dvd_sq_sub_mul_sq {p : ℕ} [Fact p.Prime] {c x y : ℤ}
    (hc : ¬ IsSquare (c : ZMod p)) (h : (p : ℤ) ∣ x ^ 2 - c * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hy : (p : ℤ) ∣ y := by
    by_contra hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x ^ 2 - c * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    apply hc
    refine ⟨(x : ZMod p) / y, ?_⟩
    field_simp
    linear_combination -h0
  refine ⟨hpr.dvd_of_dvd_pow (n := 2) ?_, hy⟩
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := h
  exact ⟨l + c * p * k ^ 2, by rw [hk] at hl; linear_combination hl⟩

/- ### Triangles and the parameters `r, s` -/

/-- A primitive right triangle `(u, v, A)` is `(r² − s², 2rs, r² + s²)` up to order: so
`u v = 2 r s (r − s)(r + s)` and `A = r² + s²`, with `r > s > 0` coprime of opposite parity. -/
theorem exists_rs {u v A : ℤ} (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (h : u ^ 2 + v ^ 2 = A ^ 2)
    (hc : IsCoprime u v) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
  -- the case of an odd first leg
  have key : ∀ {u v : ℤ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = A ^ 2 → IsCoprime u v → u % 2 = 1 →
      ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
        u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
    intro u v hu hv h hc hodd
    have hpt : PythagoreanTriple u v A := by unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
      hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hodd hA
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with hm | rfl
      · exact hm
      · simp at hv
    have hn : 0 < n := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hnm : n < m := by
      by_contra hnm
      rw [not_lt] at hnm
      nlinarith
    refine ⟨m, n, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hmn, ?_, by ring, rfl⟩
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
      rw [Int.isUnit_iff] at this
      omega
    · obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
        key hv hu (by linear_combination h) hc.symm hv2
      exact ⟨r, s, h1, h2, h3, h4, by rw [mul_comm]; exact h5, h6⟩
  · exact key hu hv h hc hu2

/-- Fermat's halving step. If `r = A²`, `r − s = C²` and `r + s = D²` are coprime squares, then
`u = (D + C)/2` and `v = (D − C)/2` form a primitive triangle with hypotenuse `A` and
`2 u v = s`. -/
theorem exists_half {r s A C D : ℤ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hr : r = A ^ 2)
    (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) (hcop : IsCoprime (r - s) (r + s)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = A ^ 2 ∧ 2 * (u * v) = s ∧ IsCoprime u v := by
  have hcd : Even (C + D) := by
    have h2 : Even (C ^ 2 + D ^ 2) := ⟨r, by linear_combination -h3 - h4⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
    exact Int.even_add.mpr h2
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, D = u + v := ⟨D - u, by ring⟩
  obtain rfl : C = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  refine ⟨u, v, hu0, hv, ?_, ?_, ?_⟩
  · have : 2 * (u ^ 2 + v ^ 2) = 2 * A ^ 2 := by linear_combination -h3 - h4 + 2 * hr
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * (2 * (u * v)) = 2 * s := by linear_combination h3 - h4
    exact mul_left_cancel₀ two_ne_zero this
  · apply isCoprime_of_isCoprime_add_sub
    have := hcop.symm
    rw [h3, h4] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)

/-- The four factors `r, s, r − s, r + s` are pairwise coprime and positive. -/
theorem four_factor_rs {p r s w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hs : 0 < s) (hsr : s < r)
    (hc : IsCoprime r s) (hodd : Odd (r - s)) (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((r = p * A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = p * B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = p * C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = p * D ^ 2)) :=
  four_factor hp hp0 hc (isCoprime_left_sub hc) (isCoprime_left_add hc) (isCoprime_right_sub hc)
    (isCoprime_right_add hc) (isCoprime_sub_add_of_odd hc hodd) (by omega) hs (by omega)
    (by omega) h

/- ### The descent for `p ≡ 3 (mod 8)` -/

/-- **Genocchi's descent step for `p ≡ 3 (mod 8)`.** If `r s (r − s)(r + s) = p w²`, then the
same holds for a smaller `r`. Of the four places for `p`, three die modulo `p` and the fourth is
Fermat's halving step. -/
theorem descent_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ} (hs : 0 < s)
    (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn1 : ¬ IsSquare (((-1 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor_rs hP hP0 hs hsr hc hodd h
  rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- `r = p A²`: `C² + D² = 2 p A²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨-, k, hk⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨2 * A ^ 2, by linear_combination -h3 - h4 + 2 * h1⟩ : (p : ℤ) ∣ C ^ 2 - -1 * D ^ 2)
    exact hcop ⟨⟨A ^ 2, h1⟩, ⟨p * k ^ 2 - A ^ 2, by linear_combination h4 - h1 + (D + p * k) * hk⟩⟩
  · -- `s = p B²`: Fermat's halving step
    obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ :=
      exists_half hC hD hs h1 h3 h4 (isCoprime_sub_add_of_odd hc hodd)
    obtain ⟨r', s', hs', hsr', hc', hodd', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
    -- `p B² = 2 u v` is even, so `B` is even
    have hBe : Even B := by
      have : Even ((p : ℤ) * B ^ 2) := ⟨u * v, by linear_combination -h2 - h2uv⟩
      rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
      refine this.resolve_left fun hpe ↦ ?_
      have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
      omega
    obtain ⟨B', rfl⟩ := hBe
    refine ⟨r', s', B', hs', hsr', hc', hodd', ?_, ?_⟩
    · have : 4 * (r' * s' * (r' - s') * (r' + s')) = 4 * (p * B' ^ 2) := by
        linear_combination -2 * hprod + h2uv + h2
      exact mul_left_cancel₀ four_ne_zero this
    · have h1 : A ≤ A ^ 2 := by nlinarith
      nlinarith
  · -- `r − s = p C²`: `D² + p C² = 2 A²`, and `2` is not a square mod `p`
    exfalso
    obtain ⟨hD', hA'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
      (⟨-C ^ 2, by linear_combination -h4 - h3 + 2 * h1⟩ : (p : ℤ) ∣ D ^ 2 - 2 * A ^ 2)
    have hr : (p : ℤ) ∣ r := h1 ▸ dvd_pow hA' two_ne_zero
    have hrs : (p : ℤ) ∣ r + s := h4 ▸ dvd_pow hD' two_ne_zero
    exact hcop ⟨hr, by simpa using dvd_sub hrs hr⟩
  · -- `r + s = p D²`: `A² + B² = p D²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨D ^ 2, by linear_combination -h1 - h2 + h4⟩ : (p : ℤ) ∣ A ^ 2 - -1 * B ^ 2)
    exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, h2 ▸ dvd_pow hB' two_ne_zero⟩

/- ### The descent for `2p`, `p ≡ 5 (mod 8)` -/

/-- The square of an odd integer is `1` modulo `8`. -/
theorem sq_emod_eight_of_odd {X : ℤ} (h : Odd X) : X ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
  omega

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_emod_four (X : ℤ) : X ^ 2 % 4 = 0 ∨ X ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd X with ⟨k, rfl⟩ | h
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have := sq_emod_eight_of_odd h
    omega

/-- An odd number of the form `X²` or `p X²`, `p ≡ 5 (mod 8)`, is `1` modulo `4`. -/
theorem emod_four_of_odd {p Y X : ℤ} (hp : p % 8 = 5) (hY : Odd Y) (h : Y = X ^ 2 ∨ Y = p * X ^ 2) :
    Y % 4 = 1 := by
  have hX : Odd X := by
    rcases h with rfl | rfl
    · exact (Int.odd_pow' two_ne_zero).mp hY
    · exact (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp hY).2
  have hX2 := sq_emod_eight_of_odd hX
  rcases h with rfl | rfl
  · omega
  · have : p * X ^ 2 % 8 = 5 := by rw [Int.mul_emod, hp, hX2]; rfl
    omega

/-- **Genocchi's descent step for `2p`, `p ≡ 5 (mod 8)`.** If `r s (r − s)(r + s) = 2p w²`,
then the same holds for a smaller `r`. The even one of `r, s` must be `s` (modulo `4`); then of
the four places for `p`, one dies modulo `8`, two die modulo `p` (`2` and `−2` are not squares)
and the last is Fermat's halving step. -/
theorem descent_two_mul_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = 2 * p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = 2 * p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP8 : (p : ℤ) % 8 = 5 := by exact_mod_cast h8
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hn2' : ¬ IsSquare (((-2 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  have hsub := isCoprime_sub_add_of_odd hc hodd
  have hodd' : Odd (r + s) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + s, by linear_combination hk⟩
  rcases Int.even_or_odd s with ⟨s₁, hs₁⟩ | hso
  · -- `s = 2 s₁`
    have hs₁0 : 0 < s₁ := by omega
    have hdvd : s₁ ∣ s := ⟨2, by rw [hs₁]; ring⟩
    have h' : r * s₁ * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r * s₁ * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hs₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_right hdvd) (isCoprime_left_sub hc) (isCoprime_left_add hc)
      ((isCoprime_right_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_right_add hc).of_isCoprime_of_dvd_left hdvd)
      hsub (by omega) hs₁0 (by omega) (by omega) h'
    rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · -- `r = p A²`: modulo `8`, `r ≡ 1` but `p A² ≡ 5`
      exfalso
      have hC8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h3 ▸ hodd))
      have hD8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h4 ▸ hodd'))
      have hro : Odd r := by
        rw [Int.odd_iff]
        obtain ⟨k, hk⟩ := hodd
        omega
      have hA8 : (p : ℤ) * A ^ 2 % 8 = 5 := by
        have hAo : Odd A := (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp (h1 ▸ hro)).2
        rw [Int.mul_emod, hP8, sq_emod_eight_of_odd hAo]; rfl
      have hB4 := sq_emod_four B
      generalize C ^ 2 = c at *
      generalize D ^ 2 = d at *
      generalize B ^ 2 = b at *
      generalize (p : ℤ) * A ^ 2 = a at *
      omega
    · -- `s = 2 p B²`: Fermat's halving step
      obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ := exists_half hC hD hs h1 h3 h4 hsub
      obtain ⟨r', s', hs', hsr', hc', hodd'', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
      have huv' : u * v = p * B ^ 2 := by
        have : 2 * (u * v) = 2 * (p * B ^ 2) := by linear_combination h2uv + hs₁ + 2 * h2
        exact mul_left_cancel₀ two_ne_zero this
      -- `p B² = u v` is even, so `B` is even
      have hBe : Even B := by
        have : Even ((p : ℤ) * B ^ 2) :=
          ⟨r' * s' * (r' - s') * (r' + s'), by linear_combination -huv' + hprod⟩
        rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
        refine this.resolve_left fun hpe ↦ ?_
        have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
        omega
      obtain ⟨B', rfl⟩ := hBe
      refine ⟨r', s', B', hs', hsr', hc', hodd'', ?_, ?_⟩
      · have : 2 * (r' * s' * (r' - s') * (r' + s')) = 2 * (2 * p * B' ^ 2) := by
          linear_combination -hprod + huv'
        exact mul_left_cancel₀ two_ne_zero this
      · have h1 : A ≤ A ^ 2 := by nlinarith
        nlinarith
    · -- `r − s = p C²`: `A² − 2 B² = p C²`, and `2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
        (⟨C ^ 2, by linear_combination -h1 + h3 + hs₁ + 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - 2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
    · -- `r + s = p D²`: `A² + 2 B² = p D²`, and `−2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2'
        (⟨D ^ 2, by linear_combination -h1 + h4 - hs₁ - 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - -2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
  · -- `s` odd, so `r = 2 r₁`; but `r ± s ≡ 1 (mod 4)` forces `r` odd
    exfalso
    obtain ⟨r₁, hr₁⟩ : Even r := by
      rw [Int.even_iff]
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hso
      omega
    have hdvd : r₁ ∣ r := ⟨2, by rw [hr₁]; ring⟩
    have h' : r₁ * s * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r₁ * s * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hr₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, -, -, -, -, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_add hc).of_isCoprime_of_dvd_left hdvd)
      (isCoprime_right_sub hc) (isCoprime_right_add hc) hsub (by omega) hs (by omega) (by omega) h'
    have key : (r - s = C ^ 2 ∨ r - s = p * C ^ 2) → (r + s = D ^ 2 ∨ r + s = p * D ^ 2) →
        False := fun h3 h4 ↦ by
      have := emod_four_of_odd hP8 hodd h3
      have := emod_four_of_odd hP8 hodd' h4
      omega
    rcases H with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    exacts [key (.inl h3) (.inl h4), key (.inl h3) (.inl h4), key (.inr h3) (.inl h4),
      key (.inl h3) (.inr h4)]

/- ### Infinite descent -/

/-- If every solution of `r s (r − s)(r + s) = m w²` gives one with a smaller `r`, there is none. -/
theorem ne_mul_sq_of_descent {m : ℤ}
    (step : ∀ {r s w : ℤ}, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) = m * w ^ 2 →
      ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
        r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ m * w ^ 2 := by
  suffices ∀ k : ℕ, ∀ {r s w : ℤ}, r ≤ k → 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ m * w ^ 2 from
    this r.toNat (Int.self_le_toNat r) hs hsr hc hodd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s w hrk hs hsr hc hodd h
    obtain ⟨r', s', w', hs', hsr', hc', hodd', h', hlt⟩ := step hs hsr hc hodd h
    exact ih r'.toNat (by omega) (Int.self_le_toNat r') hs' hsr' hc' hodd' h'

/- ### From rational triangles to `r, s` -/

/-- If `R g² = m D²` with `m` squarefree and `g ≠ 0`, then `R = m w²`. -/
theorem eq_mul_sq_of_squarefree {m R g D : ℤ} (hm : Squarefree m) (hg : g ≠ 0)
    (h : R * g ^ 2 = m * D ^ 2) : ∃ w : ℤ, R = m * w ^ 2 := by
  obtain ⟨k, g₁, D₁, hk, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D hg)
  have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk.ne')
  have h' : R * g₁ ^ 2 = m * D₁ ^ 2 :=
    mul_right_cancel₀ hk2 (by linear_combination h)
  have hdvd : g₁ ^ 2 ∣ m * D₁ ^ 2 := ⟨R, by linear_combination -h'⟩
  have hg₁ : g₁ * g₁ ∣ m := by
    rw [← sq]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow).dvd_of_dvd_mul_right hdvd
  rcases Int.isUnit_iff.mp (hm g₁ hg₁) with rfl | rfl <;>
    exact ⟨D₁, by linear_combination h'⟩

/-- A rational right triangle of squarefree area `m` gives coprime `r > s > 0` of opposite parity
with `r s (r − s)(r + s) = m w²`. -/
theorem exists_rs_of_isCongruent {m : ℕ} (hm : Squarefree m)
    (h : ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (m : ℚ)) :
    ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = m * w ^ 2 := by
  obtain ⟨x, y, z, hx, hy, h1, h2⟩ := h
  -- clear denominators
  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  set X : ℤ := x.num * y.den * z.den
  set Y : ℤ := y.num * x.den * z.den
  set Z : ℤ := z.num * x.den * y.den
  have hX0 : 0 < X := by
    have : (0 : ℚ) < X := by push_cast [X]; rw [hX]; positivity
    exact_mod_cast this
  have hY0 : 0 < Y := by
    have : (0 : ℚ) < Y := by push_cast [Y]; rw [hY]; positivity
    exact_mod_cast this
  have hXYZ : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    have : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (Z : ℚ) ^ 2 := by
      push_cast [X, Y, Z]; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  have hXY : X * Y = 2 * m * D ^ 2 := by
    have : (X : ℚ) * Y = 2 * m * (D : ℚ) ^ 2 := by
      push_cast [X, Y]; rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this
  clear_value X Y Z D
  -- divide by `g = gcd (X, Y)`
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := pos_of_mul_pos_left hX0 hg.le
  have hy' : 0 < y' := pos_of_mul_pos_left hY0 hg.le
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ Z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -hXYZ⟩
  have h1' : x' ^ 2 + y' ^ 2 = |z'| ^ 2 := by
    rw [sq_abs]
    exact mul_right_cancel₀ hg2 (by linear_combination hXYZ)
  have hz' : 0 < |z'| := by
    rcases (abs_nonneg z').lt_or_eq with h | h
    · exact h
    · rw [← h] at h1'; nlinarith
  obtain ⟨r, s, hs, hsr, hc, hodd, hprod, -⟩ :=
    exists_rs hx' hy' hz' h1' (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  obtain ⟨w, hw⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr hm) hg.ne'
    (R := r * s * (r - s) * (r + s)) (D := D)
    (mul_left_cancel₀ two_ne_zero (by linear_combination -(g : ℤ) ^ 2 * hprod + hXY))
  exact ⟨r, s, w, hs, hsr, hc, hodd, hw⟩

/- ### Genocchi's theorems -/

/-- `r s (r − s)(r + s) ≠ p w²` for a prime `p ≡ 3 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_prime_mul_sq_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_three_mod_eight hp h8) hs hsr hc hodd

/-- `r s (r − s)(r + s) ≠ 2p w²` for a prime `p ≡ 5 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_two_mul_prime_mul_sq_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ 2 * p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_two_mul_five_mod_eight hp h8) hs hsr hc hodd

/- End of the excerpt. The same descent mechanism at multiplier one and the
   two-square obstruction at multiplier two will handle the small classes. -/

private lemma oneStep {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s)
    (hodd : Odd (r - s)) (h : r * s * (r - s) * (r + s) = 1 * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = 1 * w' ^ 2 ∧ r' < r := by
  have hr : 0 < r := by omega
  have hsub : 0 < r - s := by omega
  have hsum : 0 < r + s := by omega
  have hcop := isCoprime_sub_add_of_odd hc hodd
  have hc1 := hc.mul_right ((isCoprime_left_sub hc).mul_right (isCoprime_left_add hc))
  have hc2 := (isCoprime_right_sub hc).mul_right (isCoprime_right_add hc)
  obtain ⟨A, E, ha, he, hA, hE⟩ := exists_sq_sq_eq_of_isCoprime hc1
    (show r * (s * ((r - s) * (r + s))) = w ^ 2 by linear_combination h)
    hr (by positivity)
  obtain ⟨B, F, _, _, hB, hF⟩ := exists_sq_sq_eq_of_isCoprime hc2 hE hs (by positivity)
  obtain ⟨C, D, hc', hd, hC, hD⟩ := exists_sq_sq_eq_of_isCoprime hcop hF hsub hsum
  obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ := exists_half hc' hd hs hA hC hD hcop
  obtain ⟨r', s', hs', hsr', hcop', hodd', hprod, hA'⟩ := exists_rs hu hv ha huv hcuv
  have eb : Even (B ^ 2) := ⟨u * v, by linear_combination -hB - h2uv⟩
  obtain ⟨t, rfl⟩ := (Int.even_pow' two_ne_zero).mp eb
  refine ⟨r', s', t, hs', hsr', hcop', hodd', ?_, ?_⟩
  · apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
    linear_combination -2 * hprod + h2uv + hB
  · have : A ≤ A ^ 2 := by nlinarith
    nlinarith

private lemma notTwo {r s w : ℤ} (hs : 0 < s) (hsr : s < r)
    (h : r * s * (r - s) * (r + s) = 2 * w ^ 2) : False := by
  have hr : 0 < r := by omega
  have hw : w ≠ 0 := by
    have hpos : 0 < r * s * (r - s) * (r + s) := by
      exact mul_pos (mul_pos (mul_pos hr hs) (by omega)) (by omega)
    intro he
    rw [h, he] at hpos
    norm_num at hpos
  let a := r ^ 2 - s ^ 2
  let b := 2 * r * s
  let c := r ^ 2 + s ^ 2
  have hab : a * b = (2 * w) ^ 2 := by dsimp [a, b]; linear_combination 2 * h
  have ht : a ^ 2 + b ^ 2 = c ^ 2 := by dsimp [a, b, c]; ring
  have ha : a ≠ 0 := by dsimp [a]; nlinarith
  apply not_fermat_42 (a := a) (b := 2 * w) (c := a * c) ha (by positivity)
  linear_combination a ^ 2 * ht - (a * b + (2 * w) ^ 2) * hab

/-- Only the indicated squarefree areas need to be considered. -/
theorem allowed {m : ℕ} (hm : Squarefree m)
    (h : ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (m : ℚ)) :
    (Odd m ∧ 1 < m ∧ (m.Prime → m % 8 ≠ 3)) ∨
    ∃ n : ℕ, m = 2 * n ∧ Odd n ∧ Squarefree n ∧ 1 < n ∧ (n.Prime → n % 8 ≠ 5) := by
  obtain ⟨r, s, w, hs, hsr, hc, ho, eq⟩ := exists_rs_of_isCongruent hm h
  have hnz := hm.ne_zero
  rcases Nat.even_or_odd m with he | he
  · obtain ⟨n, rfl⟩ := even_iff_two_dvd.mp he
    obtain ⟨hn, _, hsf⟩ := Nat.squarefree_mul_iff.mp hm
    push_cast at eq
    refine Or.inr ⟨n, rfl, Nat.coprime_two_left.mp hn, hsf, ?_, ?_⟩
    · by_contra! h
      have : n = 1 := by omega
      rw [this, Nat.cast_one, mul_one] at eq
      exact notTwo hs hsr eq
    · exact fun hp h5 => ne_two_mul_prime_mul_sq_five_mod_eight hp h5 hs hsr hc ho eq
  · refine Or.inl ⟨he, ?_, fun hp h3 => ne_prime_mul_sq_three_mod_eight hp h3 hs hsr hc ho eq⟩
    by_contra! hl
    have : m = 1 := by omega
    rw [this, Nat.cast_one] at eq
    exact ne_mul_sq_of_descent oneStep hs hsr hc ho eq

end FermatTriangle

private lemma natKernel (N : ℕ) (hN : 0 < N) :
    ∃ m t : ℕ, Squarefree m ∧ N = m * t ^ 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : Squarefree N
    · exact ⟨N, 1, h, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p, hp, a, ha⟩ := h
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at ha; omega)
    have hlt : a < N := by
      rw [ha]
      exact lt_mul_of_one_lt_left ha0 (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
    obtain ⟨m, t, hm, ht⟩ := ih a hlt ha0
    exact ⟨m, p * t, hm, by rw [ha, ht]; ring⟩

/-- Strip squares from the numerator times the denominator. -/
lemma rationalKernel {x : ℚ} (hx : 0 < x) :
    ∃ m : ℕ, Squarefree m ∧ IsSquare ((m : ℚ) * x) := by
  have hn := Rat.num_pos.mpr hx
  have hn' : 0 < x.num.natAbs := Int.natAbs_pos.mpr hn.ne'
  obtain ⟨m, t, hm, he⟩ := natKernel _ (Nat.mul_pos hn' x.den_pos)
  have eq : x * (x.den : ℚ) ^ 2 = m * (t : ℚ) ^ 2 := by
    have e := congrArg (fun r : ℕ => (r : ℚ)) he
    push_cast at e
    have hnq : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le]
    rw [hnq, ← Rat.mul_den_eq_num] at e
    linear_combination e
  refine ⟨m, hm, (isSquare_iff_exists_sq _).mpr ⟨m * (t : ℚ) / x.den, ?_⟩⟩
  have hd : (x.den : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (m : ℚ) * eq

/-- Euclid's triangle with parameter A scales to a triangle of area m. -/
lemma triangleFromSquare {A : ℚ} {m : ℕ} (ha : 1 < A) (hm : 0 < m)
    (hs : IsSquare ((m : ℚ) * A * (A ^ 2 - 1))) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (m : ℚ) := by
  have hA : 0 < A := by linarith
  have hsub : 0 < A ^ 2 - 1 := by nlinarith
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have hz0 : 0 < |z| := by
    apply abs_pos.mpr
    intro h
    have hp : 0 < (m : ℚ) * A * (A ^ 2 - 1) := by positivity
    rw [hz, h] at hp
    norm_num at hp
  let u := (m : ℚ) / |z|
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u * (A ^ 2 - 1), u * (2 * A), u * (A ^ 2 + 1), by positivity, by positivity,
    by ring, ?_⟩
  have he : (m : ℚ) * A * (A ^ 2 - 1) = |z| ^ 2 := hz.trans (sq_abs z).symm
  dsimp only [u]
  field_simp
  linear_combination he

/-- Normalize the three gaps at a common edge. The shared edge is z, the face
diagonals through z are b,c, and d is the space diagonal. -/
lemma normalizeGaps {x y z a b c d : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha : x ^ 2 + y ^ 2 = a ^ 2) (hb2 : x ^ 2 + z ^ 2 = b ^ 2)
    (hc2 : y ^ 2 + z ^ 2 = c ^ 2) (hd2 : x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2) :
    ∃ A B R : ℚ, 1 < A ∧ 1 < B ∧ 0 < R ∧
      R = b + c - d - z ∧ A * R = d - z + b - c ∧ B * R = d - z + c - b ∧
      (2 * x / R) ^ 2 = B * (A ^ 2 - 1) ∧
      (2 * y / R) ^ 2 = A * (B ^ 2 - 1) ∧
      (2 * a / R) ^ 2 = (A + B) * (A * B - 1) ∧
      4 * z / R = A * B - (A + B) - 1 := by
  have hbz : z < b := by nlinarith [sq_pos_of_pos hx]
  have hcz : z < c := by nlinarith [sq_pos_of_pos hy]
  have hdb : b < d := by nlinarith [sq_pos_of_pos hy]
  have hdc : c < d := by nlinarith [sq_pos_of_pos hx]
  let R := b + c - d - z
  let p := d - z + b - c
  let q := d - z + c - b
  have e : d ^ 2 + z ^ 2 = b ^ 2 + c ^ 2 := by linear_combination hb2 + hc2 - hd2
  have hp : 0 < p := by unfold p; linarith
  have hq : 0 < q := by unfold q; linarith
  have eq : q * (b - z) = R * (d + c) := by unfold q R; linear_combination e
  have ep : p * (c - z) = R * (d + b) := by unfold p R; linear_combination e
  have hr : 0 < R := pos_of_mul_pos_left
    (eq ▸ mul_pos hq (sub_pos.mpr hbz) : 0 < R * (d + c)) (by positivity)
  have ex : q * (p ^ 2 - R ^ 2) = 4 * R * x ^ 2 := by
    calc
      _ = 4 * (q * (b - z)) * (d - c) := by dsimp [p, R]; ring
      _ = _ := by rw [eq]; linear_combination 4 * R * (hc2 - hd2)
  have ey : p * (q ^ 2 - R ^ 2) = 4 * R * y ^ 2 := by
    calc
      _ = 4 * (p * (c - z)) * (d - b) := by dsimp [q, R]; ring
      _ = _ := by rw [ep]; linear_combination 4 * R * (hb2 - hd2)
  have ez : p * q - R * (p + q) - R ^ 2 = 4 * z * R := by
    unfold p q R
    linear_combination 2 * e
  have ex' : (2 * x / R) ^ 2 = q / R * ((p / R) ^ 2 - 1) := by
    field_simp
    linear_combination -ex
  have ey' : (2 * y / R) ^ 2 = p / R * ((q / R) ^ 2 - 1) := by
    field_simp
    linear_combination -ey
  refine ⟨p / R, q / R, R, (one_lt_div hr).mpr ?_, (one_lt_div hr).mpr ?_, hr, rfl,
    div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne', ex', ey', ?_, ?_⟩
  · unfold p R; linarith
  · unfold q R; linarith
  · calc
      _ = (2 * x / R) ^ 2 + (2 * y / R) ^ 2 := by
        field_simp
        nlinarith
      _ = _ := by rw [ex', ey']; ring
  · field_simp
    linear_combination -ez

/-- Choose z largest. Then A is already greater than 3 + sqrt 8,
expressed without any irrational constants. -/
private lemma gapSize {A B x z R : ℚ} (ha : 1 < A) (hb : 1 < B)
    (hx : 0 < x) (hxz : x ≤ z) (hr : 0 < R)
    (e : (2 * x / R) ^ 2 = A * (B ^ 2 - 1)) (f : 4 * z / R = A * B - (A + B) - 1) :
    4 * A < (A - 1) ^ 2 := by
  have ha' : 0 < A := by linarith
  have h : 2 * (2 * x / R) < (A - 1) * (B - 1) := by
    have h' : 4 * x / R ≤ 4 * z / R :=
      div_le_div_of_nonneg_right (by linarith) hr.le
    rw [f] at h'
    rw [← mul_div_assoc, ← mul_assoc, show (2 : ℚ) * 2 = 4 by norm_num]
    linarith
  have hh := (sq_lt_sq₀ (show 0 ≤ 2 * (2 * x / R) by positivity)
    (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)).le).mpr h
  rw [mul_pow, e, mul_pow] at hh
  have e' : (B - 1) ^ 2 < B ^ 2 - 1 := by nlinarith
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (B - 1))
  exact (mul_lt_mul_of_pos_left e' (show 0 < 4 * A by positivity)).trans
    (by convert hh using 1; ring)

/-- The inverse formulas. Given the three indicated squares one obtains a
rational cuboid with the displayed three edges, three faces and space diagonal. -/
lemma reconstruct {A B X Y L : ℚ}
    (hX : X ^ 2 = B * (A ^ 2 - 1))
    (hY : Y ^ 2 = A * (B ^ 2 - 1))
    (hL : L ^ 2 = (A + B) * (A * B - 1)) :
    let z := A * B - (A + B) - 1
    let b := A * B + (A - B) + 1
    let c := A * B + (B - A) + 1
    let d := A * B + (A + B) - 1
    (2 * X) ^ 2 + (2 * Y) ^ 2 = (2 * L) ^ 2 ∧
    (2 * X) ^ 2 + z ^ 2 = b ^ 2 ∧
    (2 * Y) ^ 2 + z ^ 2 = c ^ 2 ∧
    (2 * X) ^ 2 + (2 * Y) ^ 2 + z ^ 2 = d ^ 2 := by
  dsimp only
  rw [mul_pow, mul_pow, mul_pow, hX, hY, hL]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- A single squareclass simultaneously governs both area tests. -/
private lemma twistSquare {A B : ℚ} {m : ℕ} (hb : 1 < B)
    (hAB : IsSquare ((m : ℚ) * (A * B)))
    (hA : IsSquare (B * (A ^ 2 - 1))) :
    IsSquare ((m : ℚ) * A * (A ^ 2 - 1)) := by
  have hb' : B ≠ 0 := by linarith
  have e : (m : ℚ) * A * (A ^ 2 - 1) =
      (m * (A * B)) * (B * (A ^ 2 - 1)) / (B * B) := by field_simp
  rw [e]
  exact (hAB.mul hA).div (IsSquare.mul_self _)

private lemma untwist {A B : ℚ} {m : ℕ} (ha : 1 < A) (hb : 1 < B) (hm : 0 < m)
    (hAB : IsSquare ((m : ℚ) * (A * B)))
    (hA : IsSquare ((m : ℚ) * A * (A ^ 2 - 1))) :
    IsSquare (B * (A ^ 2 - 1)) := by
  have ha' : A ≠ 0 := by linarith
  have hb' : B ≠ 0 := by linarith
  have e : B * (A ^ 2 - 1) =
      ((m : ℚ) * A * (A ^ 2 - 1)) * (B * B) / (m * (A * B)) := by field_simp
  rw [e]
  exact (hA.mul (IsSquare.mul_self _)).div hAB

/-- No extraneous rational boxes are introduced by the square tests. -/
lemma testsToBox {m : ℕ} {A B : ℚ} (hm : 0 < m) (ha : 1 < A) (hab : A ≤ B)
    (hsize : 4 * A < (A - 1) ^ 2)
    (hAB : IsSquare ((m : ℚ) * (A * B)))
    (hA : IsSquare ((m : ℚ) * A * (A ^ 2 - 1)))
    (hB : IsSquare ((m : ℚ) * B * (B ^ 2 - 1)))
    (hface : IsSquare ((A + B) * (A * B - 1))) :
    ∃ x y z a b c d : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 2 + y ^ 2 = a ^ 2 ∧ x ^ 2 + z ^ 2 = b ^ 2 ∧ y ^ 2 + z ^ 2 = c ^ 2 ∧
      x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 := by
  have hb := ha.trans_le hab
  obtain ⟨X, hx⟩ := (isSquare_iff_exists_sq _).mp (untwist ha hb hm hAB hA)
  have hBA : IsSquare ((m : ℚ) * (B * A)) := by rwa [mul_comm B A]
  obtain ⟨Y, hy⟩ := (isSquare_iff_exists_sq _).mp (untwist hb ha hm hBA hB)
  obtain ⟨L, hl⟩ := (isSquare_iff_exists_sq _).mp hface
  have hx' : 0 < X ^ 2 := hx ▸ mul_pos (by linarith : 0 < B) (by nlinarith : 0 < A ^ 2 - 1)
  have hy' : 0 < Y ^ 2 := hy ▸ mul_pos (by linarith : 0 < A) (by nlinarith : 0 < B ^ 2 - 1)
  have ax : 0 < |X| := abs_pos.mpr (by intro e; simp [e] at hx')
  have ay : 0 < |Y| := abs_pos.mpr (by intro e; simp [e] at hy')
  have hz : 0 < A * B - (A + B) - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hab)]
  exact ⟨2 * |X|, 2 * |Y|, A * B - (A + B) - 1, 2 * L, A * B + (A - B) + 1,
    A * B + (B - A) + 1, A * B + (A + B) - 1, by positivity, by positivity, hz,
    reconstruct ((sq_abs X).trans hx.symm) ((sq_abs Y).trans hy.symm) hl.symm⟩

private lemma orderedBox {x y z a b c d : ℚ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha : x ^ 2 + y ^ 2 = a ^ 2) (hb2 : x ^ 2 + z ^ 2 = b ^ 2)
    (hc2 : y ^ 2 + z ^ 2 = c ^ 2) (hd2 : x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2) :
    ∃ (m : ℕ) (A B : ℚ), Squarefree m ∧ 1 < A ∧ A ≤ B ∧
      4 * A < (A - 1) ^ 2 ∧
      4 * A * (B ^ 2 - 1) ≤ (A * B - (A + B) - 1) ^ 2 ∧
      IsSquare ((m : ℚ) * (A * B)) ∧
      IsSquare ((m : ℚ) * A * (A ^ 2 - 1)) ∧
      IsSquare ((m : ℚ) * B * (B ^ 2 - 1)) ∧
      IsSquare ((A + B) * (A * B - 1)) := by
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  obtain ⟨A, B, R, hA, hB, hr, _, hp, hq, ex, ey, el, ez⟩ :=
    normalizeGaps hx hy hz hb hc hd ha hb2 hc2 hd2
  have hbc : b ≤ c := (sq_le_sq₀ hb.le hc.le).mp (by
    rw [← hb2, ← hc2]
    exact add_le_add_left ((sq_le_sq₀ hx.le hy.le).mpr hxy) _)
  have hab : A ≤ B := le_of_mul_le_mul_right (by rw [hp, hq]; linarith) hr
  have hs := gapSize hA hB hy hyz hr ey ez
  have hs' : 4 * A * (B ^ 2 - 1) ≤ (A * B - (A + B) - 1) ^ 2 := by
    rw [← ez, mul_assoc, ← ey, show 4 * (2 * y / R) ^ 2 = (4 * y / R) ^ 2 by ring]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (div_le_div_of_nonneg_right (by linarith) hr.le)
  obtain ⟨m, hm, hmAB⟩ := rationalKernel (show 0 < A * B from mul_pos (by linarith) (by linarith))
  have hmBA : IsSquare ((m : ℚ) * (B * A)) := by rwa [mul_comm B A]
  exact ⟨m, A, B, hm, hA, hab, hs, hs', hmAB,
    twistSquare hB hmAB ((isSquare_iff_exists_sq _).mpr ⟨_, ex.symm⟩),
    twistSquare hA hmBA ((isSquare_iff_exists_sq _).mpr ⟨_, ey.symm⟩),
    (isSquare_iff_exists_sq _).mpr ⟨_, el.symm⟩⟩

/-- Sort the three edges and choose the two face diagonals through the largest. -/
lemma boxToTests {x y z a b c d : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha2 : x ^ 2 + y ^ 2 = a ^ 2) (hb2 : x ^ 2 + z ^ 2 = b ^ 2)
    (hc2 : y ^ 2 + z ^ 2 = c ^ 2) (hd2 : x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2) :
    ∃ (m : ℕ) (A B : ℚ), Squarefree m ∧ 1 < A ∧ A ≤ B ∧
      4 * A < (A - 1) ^ 2 ∧
      4 * A * (B ^ 2 - 1) ≤ (A * B - (A + B) - 1) ^ 2 ∧
      IsSquare ((m : ℚ) * (A * B)) ∧
      IsSquare ((m : ℚ) * A * (A ^ 2 - 1)) ∧
      IsSquare ((m : ℚ) * B * (B ^ 2 - 1)) ∧
      IsSquare ((A + B) * (A * B - 1)) := by
  have ha' := (add_comm _ _).trans ha2
  have hb' := (add_comm _ _).trans hb2
  have hc' := (add_comm _ _).trans hc2
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact orderedBox hx hxy hyz hb hc hd ha2 hb2 hc2 hd2
    rcases le_total x z with hxz | hzx
    · exact orderedBox hx hxz hzy ha hc hd hb2 ha2 hc' (by linear_combination hd2)
    · exact orderedBox hz hzx hxy hc ha hd hb' hc' ha2 (by linear_combination hd2)
  · rcases le_total x z with hxz | hzx
    · exact orderedBox hy hyx hxz hc hb hd ha' hc2 hb2 (by linear_combination hd2)
    rcases le_total y z with hyz | hzy
    · exact orderedBox hy hyz hzx ha hb hd hc2 ha' hb' (by linear_combination hd2)
    · exact orderedBox hz hzy hyx hb ha hd hc' hb' ha' (by linear_combination hd2)

open OMA.S_arxiv_2605_00573
open OMA.R_arxiv_2605_00573_R1 (u_pos v_pos w_pos pythagorean_u_v_w canonical_decomposition)

/-- Restore the common factor and exhibit all the lengths before taking any ratios. -/
lemma masterToTests {a b m n r : ℕ} (hit : IsMasterHit a b m n)
    (he : ((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
      ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 = r ^ 2) :
    ∃ (m : ℕ) (A B : ℚ), Squarefree m ∧ 1 < A ∧ A ≤ B ∧
      4 * A < (A - 1) ^ 2 ∧
      4 * A * (B ^ 2 - 1) ≤ (A * B - (A + B) - 1) ^ 2 ∧
      IsSquare ((m : ℚ) * (A * B)) ∧
      IsSquare ((m : ℚ) * A * (A ^ 2 - 1)) ∧
      IsSquare ((m : ℚ) * B * (B ^ 2 - 1)) ∧
      IsSquare ((A + B) * (A * B - 1)) := by
  obtain ⟨hb, hab, hn, hmn, _, _, _, _, q, hq⟩ := hit
  let d := Nat.gcd (w a b * u m n) (u a b * v m n) * r
  have hd : spaceDiagonalSquared a b m n = d ^ 2 := by
    rw [canonical_decomposition, he]
    exact (mul_pow _ _ _).symm
  let x := u a b * u m n
  let y := v a b * u m n
  let z := u a b * v m n
  let f := w a b * u m n
  let g := u a b * w m n
  have xx : 0 < x := Nat.mul_pos (u_pos hab) (u_pos hmn)
  have yy : 0 < y := Nat.mul_pos (v_pos hb hab) (u_pos hmn)
  have zz : 0 < z := Nat.mul_pos (u_pos hab) (v_pos hn hmn)
  have ff : 0 < f := Nat.mul_pos (w_pos hab) (u_pos hmn)
  have gg : 0 < g := Nat.mul_pos (u_pos hab) (w_pos hmn)
  have hxy : x ^ 2 + y ^ 2 = f ^ 2 := by
    dsimp only [x, y, f]
    rw [mul_pow, mul_pow, mul_pow, ← add_mul, pythagorean_u_v_w hab.le]
  have hxz : x ^ 2 + z ^ 2 = g ^ 2 := by
    dsimp only [x, z, g]
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, pythagorean_u_v_w hmn.le]
  have hyz : y ^ 2 + z ^ 2 = q ^ 2 := hq.symm
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 := by rw [hxy]; exact hd
  have qq : 0 < q := Nat.pos_of_ne_zero (by
    intro hz
    have : 0 < y ^ 2 + z ^ 2 := by positivity
    rw [hyz, hz] at this
    norm_num at this)
  have dd : 0 < d := Nat.pos_of_ne_zero (by
    intro hz
    have : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by positivity
    rw [hxyz, hz] at this
    norm_num at this)
  exact boxToTests (x := x) (y := y) (z := z) (a := f) (b := g) (c := q) (d := d)
    (by exact_mod_cast xx) (by exact_mod_cast yy) (by exact_mod_cast zz)
    (by exact_mod_cast ff) (by exact_mod_cast gg) (by exact_mod_cast qq) (by exact_mod_cast dd)
    (by exact_mod_cast hxy) (by exact_mod_cast hxz) (by exact_mod_cast hyz) (by exact_mod_cast hxyz)

/-- Squarefree odd area. Genocchi removes the prime class 3 modulo 8. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 1 < n → (n.Prime → n % 8 ≠ 3) →
    ∀ A B : ℚ, 1 < A → A ≤ B → 4 * A < (A - 1) ^ 2 →
    4 * A * (B ^ 2 - 1) ≤ (A * B - (A + B) - 1) ^ 2 →
    IsSquare ((n : ℚ) * (A * B)) →
    IsSquare ((n : ℚ) * A * (A ^ 2 - 1)) →
    IsSquare ((n : ℚ) * B * (B ^ 2 - 1)) →
    ¬ IsSquare ((A + B) * (A * B - 1))

/-- Twice an odd squarefree area parameter. The excluded prime class is
    5 modulo 8 in this branch. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 1 < n → (n.Prime → n % 8 ≠ 5) →
    ∀ A B : ℚ, 1 < A → A ≤ B → 4 * A < (A - 1) ^ 2 →
    4 * A * (B ^ 2 - 1) ≤ (A * B - (A + B) - 1) ^ 2 →
    IsSquare (2 * (n : ℚ) * (A * B)) →
    IsSquare (2 * (n : ℚ) * A * (A ^ 2 - 1)) →
    IsSquare (2 * (n : ℚ) * B * (B ^ 2 - 1)) →
    ¬ IsSquare ((A + B) * (A * B - 1))

theorem main : H1 → H2 → OMA.R_arxiv_2605_00573_R1.H1 := by
  intro h1 h2 a b m n hit r he
  obtain ⟨k, A, B, hk, ha, hab, hs, ht, hAB, hA, hB, hface⟩ := masterToTests hit he
  have tri := triangleFromSquare ha (Nat.pos_of_ne_zero hk.ne_zero) hA
  rcases FermatTriangle.allowed hk tri with ⟨ho, hl, hp⟩ | ⟨u, rfl, ho, hu, hl, hp⟩
  · exact h1 k hk ho hl hp A B ha hab hs ht hAB hA hB hface
  · push_cast at hAB hA hB
    exact h2 u hu ho hl hp A B ha hab hs ht hAB hA hB hface

end OMA.R_arxiv_2605_00573_R1_H1_R2
