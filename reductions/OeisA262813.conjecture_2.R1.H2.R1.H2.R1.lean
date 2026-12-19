import OMAReductions.R_OeisA262813_conjecture_2_R1_H2_R1

-- Reduction OeisA262813.conjecture_2.R1.H2.R1.H2.R1 of step OeisA262813.conjecture_2.R1.H2.R1.H2
-- Credit: @GTXFerrari

/-!
# A prime factor test for the first contributing cube

For r = n - x^3 write m = 8r + 1. Following the character normalization
of the parent reduction by @er3s56, compute the divisor sum by
multiplicative convolution with zeta. Compare the binary count proved
separately by @longvvy in the sibling step. No sibling proof is imported.

For nonsquare r the local obstruction is an odd valuation at a prime
in class 5 or 7 modulo 8. When there is no obstruction, the contribution
equals two precisely if m is the square of a product of primes in those
classes, optionally times one prime in class 1. For square r every
prime divisor of m is in class 1 or 3. After the correction for the
excluded triangular index, the contribution is positive exactly when
m is composite and equals two exactly for semiprimes and prime cubes.

The full sum counts twice the representations. Only the first positive
term matters unless it is two. In that case and only that case we need
a later positive term. The four arithmetic hypotheses remain open.
-/

namespace OMA.R_OeisA262813_conjecture_2_R1_H2_R1_H2_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction


/-- The first admissible cubic shift exists. This is a prime factor test. -/
def H1 : Prop := ∀ n : ℕ, 306 < n →
    let pass : ℕ → Prop := fun r =>
      let m := 8*r+1
      (r.sqrt ^ 2 = r ∧ 1 < m ∧ ¬m.Prime) ∨
      (r.sqrt ^ 2 ≠ r ∧ ∀ p ∈ m.primeFactors,
        p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p))
    ∃ x : ℕ, x^3 ≤ n ∧ pass (n-x^3)

/-- The first admissible residual is a square and its shifted value is a semiprime or prime cube. -/
def H2 : Prop := ∀ n : ℕ, 306 < n →
    let pass : ℕ → Prop := fun r =>
      let m := 8*r+1
      (r.sqrt ^ 2 = r ∧ 1 < m ∧ ¬m.Prime) ∨
      (r.sqrt ^ 2 ≠ r ∧ ∀ p ∈ m.primeFactors,
        p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p))
    ∀ x : ℕ, x^3 ≤ n → (∀ y < x, ¬pass (n-y^3)) →
      let r := n-x^3
      let m := 8*r+1
      r.sqrt ^ 2 = r → (1 < m ∧ ¬m.Prime) →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q) ∨ (∃ p : ℕ, p.Prime ∧ m = p^3)) →
      ∃ y : ℕ, x < y ∧ y^3 ≤ n ∧ pass (n-y^3)

/-- The first admissible residual is a nonsquare and its shifted value is an inert square. -/
def H3 : Prop := ∀ n : ℕ, 306 < n →
    let pass : ℕ → Prop := fun r =>
      let m := 8*r+1
      (r.sqrt ^ 2 = r ∧ 1 < m ∧ ¬m.Prime) ∨
      (r.sqrt ^ 2 ≠ r ∧ ∀ p ∈ m.primeFactors,
        p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p))
    ∀ x : ℕ, x^3 ≤ n → (∀ y < x, ¬pass (n-y^3)) →
      let r := n-x^3
      let m := 8*r+1
      r.sqrt ^ 2 ≠ r → ∀ t : ℕ, m = t^2 →
      (∀ p ∈ t.primeFactors, p % 8 = 5 ∨ p % 8 = 7) →
      ∃ y : ℕ, x < y ∧ y^3 ≤ n ∧ pass (n-y^3)

/-- The nonsquare residual has shifted value an inert square times a prime in class 1. -/
def H4 : Prop := ∀ n : ℕ, 306 < n →
    let pass : ℕ → Prop := fun r =>
      let m := 8*r+1
      (r.sqrt ^ 2 = r ∧ 1 < m ∧ ¬m.Prime) ∨
      (r.sqrt ^ 2 ≠ r ∧ ∀ p ∈ m.primeFactors,
        p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p))
    ∀ x : ℕ, x^3 ≤ n → (∀ y < x, ¬pass (n-y^3)) →
      let r := n-x^3
      let m := 8*r+1
      r.sqrt ^ 2 ≠ r → ∀ t b : ℕ, m = b * t^2 →
      (∀ p ∈ t.primeFactors, p % 8 = 5 ∨ p % 8 = 7) → b.Prime → b % 8 = 1 →
      ∃ y : ℕ, x < y ∧ y^3 ≤ n ∧ pass (n-y^3)

/-- The local factor at an inert prime. -/
lemma alternating (e : ℕ) :
    (∑ i ∈ range (e+1), (-1 : ℤ)^i) = if Even e then 1 else 0 := by
  have h := geom_sum_mul (-1 : ℤ) (e+1)
  rw [pow_succ] at h
  split
  · next he => rw [he.neg_one_pow] at h; omega
  · next he => rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at h; omega

/-- Factor the character sum by convolving the quadratic character with zeta.
A prime in class 5 or 7 with odd exponent makes the whole product vanish. -/
lemma character_sum (m : ℕ) (odd : Odd m) :
    let chi : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1
      else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0
    let S := m.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3)
    (∑ d ∈ m.divisors, chi d) =
      if ∀ p ∈ m.primeFactors, p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p)
      then ((∏ p ∈ S, (m.factorization p + 1) : ℕ) : ℤ) else 0 := by
  intro chi S
  let a : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₈' n, by simp⟩
  have char_apply (n : ℕ) : a n = ZMod.χ₈' n := rfl
  have mult : a.IsMultiplicative := by
    refine ⟨by simp [char_apply], ?_⟩
    intro x y _
    rw [char_apply,char_apply,char_apply,Nat.cast_mul,map_mul]
  have cmp (n : ℕ) : chi n = a n := by
    rw [char_apply,ZMod.χ₈'_nat_eq_if_mod_eight]
    dsimp [chi]
    split_ifs <;> omega
  let b : ArithmeticFunction ℤ := a * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have multb : b.IsMultiplicative := mult.mul isMultiplicative_zeta.natCast
  have val (n : ℕ) : b n = ∑ d ∈ n.divisors, a d := coe_mul_zeta_apply
  have pp (p : ℕ) (hp : p ∈ m.primeFactors) (e : ℕ) : b (p^e) =
      if p % 8 = 1 ∨ p % 8 = 3 then (↑(e+1 : ℕ) : ℤ) else if Even e then 1 else 0 := by
    have po := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
    rw [val,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp_rw [char_apply,Nat.cast_pow,map_pow,ZMod.χ₈'_nat_eq_if_mod_eight,if_neg (by omega : p % 2 ≠ 0)]
    by_cases s : p % 8 = 1 ∨ p % 8 = 3
    · simp [s]
    · simpa only [if_neg s] using alternating e
  simp_rw [cmp]
  rw [← val, multb.multiplicative_factorization b (by have := Nat.odd_iff.mp odd; omega : m ≠ 0)]
  change (∏ p ∈ m.factorization.support, b (p ^ m.factorization p)) = _
  rw [Nat.support_factorization]
  by_cases good : ∀ p ∈ m.primeFactors, p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p)
  · rw [if_pos good]
    unfold S
    rw [prod_filter, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [pp p hp]
    have po := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
    split
    · rfl
    · next hs => rw [if_pos (good p hp (by omega)),Nat.cast_one]
  · rw [if_neg good]
    push Not at good
    obtain ⟨p,hp,s,e⟩ := good
    apply prod_eq_zero hp
    rw [pp p hp, if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 3)), if_neg e]

lemma square_iff (m : ℕ) (nz : m ≠ 0) :
    m.sqrt ^ 2 = m ↔ ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
  constructor
  · intro h p _
    have eq := congrArg (fun n : ℕ => n.factorization p) h
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,two_mul] at eq
    exact ⟨m.sqrt.factorization p, eq.symm⟩
  · intro e
    let t := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
    have eq : t ^ 2 = m := by
      unfold t
      rw [← prod_pow]
      refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization nz).symm
      refine prod_congr rfl fun p hp => ?_
      rw [← pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp (e p hp))]
    rw [← eq,Nat.sqrt_eq']

/-- When r is a square, -2 is a square modulo every prime factor
of 8r+1. In particular the correction for excluding index zero
never occurs together with an inert prime obstruction. -/
lemma square_split (r : ℕ) (hr : r.sqrt ^ 2 = r) (p : ℕ)
    (hp : p ∈ (8*r+1).primeFactors) : p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have : Fact (Nat.Prime p) := ⟨prime⟩
  have ne : p ≠ 2 := by
    intro e
    rw [e] at dv
    omega
  apply (ZMod.exists_sq_eq_neg_two_iff ne).mp
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [← hr] at z
  push_cast at z
  refine ⟨4 * (r.sqrt : ZMod p), ?_⟩
  linear_combination -2 * z

lemma weight_odd (m : ℕ) (nz : m ≠ 0) (S : Finset ℕ) (sub : S ⊆ m.primeFactors)
    (rest : ∀ p ∈ m.primeFactors, p ∉ S → Even (m.factorization p)) :
    Odd (∏ p ∈ S, (m.factorization p + 1)) ↔ m.sqrt ^ 2 = m := by
  rw [square_iff m nz]
  constructor
  · intro ho p hp
    by_cases h : p ∈ S
    · have hv := ho.of_dvd_nat (dvd_prod_of_mem (fun p => m.factorization p + 1) h)
      rw [Nat.odd_iff] at hv
      rw [Nat.even_iff]
      omega
    · exact rest _ hp h
  · intro e
    apply prod_induction _ Odd (fun _ _ => Odd.mul) (by decide)
    intro p hp
    exact (e p (sub hp)).add_odd (by decide)

/-- The square correction rounds a positive divisor product up to the
next even integer if the product is odd. -/
lemma thresholds (m D : ℕ) (h : Odd D ↔ m.sqrt ^ 2 = m) :
    let v : ℤ := D + (if m.sqrt ^ 2 = m then 1 else 0)
    (v = 0 ↔ D = 0) ∧ (v = 2 ↔ 1 ≤ D ∧ D ≤ 2) ∧
    (v = 4 ↔ 3 ≤ D ∧ D ≤ 4) ∧ (2 ≤ v ↔ 1 ≤ D) ∧ (4 ≤ v ↔ 3 ≤ D) ∧
    (6 ≤ v ↔ 5 ≤ D) := by
  rw [Nat.odd_iff] at h
  dsimp only
  split <;> omega

/-- The small Euler products are characterized by absence of a pair
of prime factors from S, with a double occurrence allowed. -/
lemma sparse_iff (m : ℕ) (nz : m ≠ 0) (S : Finset ℕ) (sub : S ⊆ m.primeFactors) :
    (∏ p ∈ S, (m.factorization p + 1)) ≤ 2 ↔
    ∀ p ∈ S, ∀ q ∈ S, ¬ p * q ∣ m := by
  have facts (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ∣ m ∧ 1 ≤ m.factorization p := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp (sub hp)
    exact ⟨pr,d,(pr.dvd_iff_one_le_factorization nz).mp d⟩
  have same (p : ℕ) (hp : p ∈ S) : p*p ∣ m ↔ 2 ≤ m.factorization p := by
    rw [← pow_two, (facts p hp).1.pow_dvd_iff_le_factorization nz]
  constructor
  · intro small p hp q hq dv
    have lone : m.factorization p + 1 ≤ ∏ i ∈ S, (m.factorization i + 1) := by
      simpa using (prod_le_prod_of_subset_of_one_le
        (f := fun i => m.factorization i + 1) (singleton_subset_iff.mpr hp)
        (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.succ_pos _))
    by_cases eq : p = q
    · subst q
      have := (same p hp).mp dv
      omega
    have inc : ({p,q} : Finset ℕ) ⊆ S := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact hp
      · exact (mem_singleton.mp h).symm ▸ hq
    have le := (prod_le_prod_of_subset_of_one_le (f := fun i => m.factorization i + 1)
      inc (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.succ_pos _)).trans small
    rw [prod_insert (by simpa using eq : p ∉ ({q} : Finset ℕ)),prod_singleton] at le
    have a := (facts p hp).2.2
    have b := (facts q hq).2.2
    nlinarith
  · intro avoid
    by_cases h : S.Nonempty
    · obtain ⟨p,hp⟩ := h
      have fp := facts p hp
      have low : ¬2 ≤ m.factorization p := fun he => avoid _ hp _ hp ((same _ hp).mpr he)
      rw [prod_eq_single_of_mem p hp]
      · omega
      intro q hq ne
      have fq := facts q hq
      have cop := (Nat.coprime_primes fp.1 fq.1).mpr ne.symm
      exact (avoid _ hp _ hq (cop.mul_dvd_of_dvd_of_dvd fp.2.1 fq.2.1)).elim
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- More than two divisors is precisely compositeness, with one excluded. -/
lemma many_divisors (m : ℕ) (nz : m ≠ 0) :
    3 ≤ m.divisors.card ↔ 1 < m ∧ ¬m.Prime := by
  constructor
  · intro h
    by_cases hm : m = 1
    · simp [hm] at h
    refine ⟨by omega, ?_⟩
    intro prime
    have sub : m.divisors ⊆ ({1,m} : Finset ℕ) := by
      intro d hd
      simp only [mem_insert,mem_singleton]
      exact (Nat.dvd_prime prime).mp (Nat.mem_divisors.mp hd).1
    have le := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_singleton] at le
    omega
  · rintro ⟨hm,notpr⟩
    obtain ⟨d,dv,lo,hi⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ m)).mp notpr
    have sub : ({1,d,m} : Finset ℕ) ⊆ m.divisors := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      apply Nat.mem_divisors.mpr
      refine ⟨?_,nz⟩
      rcases ha with rfl|rfl|rfl
      · exact one_dvd _
      · exact dv
      · exact dvd_refl _
    have c : ({1,d,m} : Finset ℕ).card = 3 := by
      simp [show 1 ≠ d by omega,hm.ne,hi.ne]
    exact c ▸ card_le_card sub

/-- A product of three nonunits with at most four divisors can only
be a cube. The four divisors along any strict chain must exhaust them. -/
lemma chain_four (p q u : ℕ) (a : 1 < p) (b : 1 < q) (c : 1 < u)
    (few : (p*q*u).divisors.card ≤ 4) : p = q ∧ q = u := by
  have p0 : 0 < p := by omega
  have q0 : 0 < q := by omega
  have u0 : 0 < u := by omega
  have h1 : p < p*q := by nlinarith
  have h2 : q < p*q := by nlinarith
  have h3 : p*q < p*q*u := by nlinarith
  have h4 : p < p*u := by nlinarith
  have h5 : p*u < p*q*u := by nlinarith [Nat.mul_lt_mul_of_pos_right h1 u0]
  have nz : p*q*u ≠ 0 := by positivity
  let S : Finset ℕ := {1,p,p*q,p*q*u}
  have sub : S ⊆ (p*q*u).divisors := by
    intro d hd
    simp only [S,mem_insert,mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,nz⟩
    rcases hd with rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact (dvd_mul_right _ q).trans (dvd_mul_right _ u)
    · exact dvd_mul_right _ _
    · exact dvd_refl _
  have size : S.card = 4 := by
    simp [S,a.ne,h1.ne,h3.ne,show 1 ≠ p*q by omega,
      show 1 ≠ p*q*u by omega,show p ≠ p*q*u by omega]
  have eq := eq_of_subset_of_card_le sub (few.trans size.ge)
  have qm : q ∈ S := by
    rw [eq]
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left q p).trans (dvd_mul_right _ _), nz⟩
  have pm : p*u ∈ S := by
    rw [eq]
    exact Nat.mem_divisors.mpr ⟨⟨q,by ring⟩, nz⟩
  simp only [S,mem_insert,mem_singleton] at qm pm
  exact ⟨by omega, Nat.eq_of_mul_eq_mul_left p0 (by omega : p*q = p*u)⟩

/-- The only composite numbers with at most four divisors are
semiprimes (including squares of primes) and cubes of primes. -/
lemma small_composite (m : ℕ) (hm : 1 < m) (comp : ¬m.Prime) :
    m.divisors.card ≤ 4 ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q) ∨ (∃ p : ℕ, p.Prime ∧ m = p^3) := by
  constructor
  · intro few
    obtain ⟨p,pr,k,eq⟩ := Nat.exists_prime_and_dvd hm.ne'
    have lo : 1 < k := by
      by_contra! h
      interval_cases k <;> simp_all
    by_cases kp : k.Prime
    · exact Or.inl ⟨p,k,pr,kp,eq⟩
    obtain ⟨q,qr,u,ku⟩ := Nat.exists_prime_and_dvd lo.ne'
    have hi : 1 < u := by
      by_contra! h
      interval_cases u <;> simp_all
    rw [eq,ku,← mul_assoc] at few
    obtain ⟨pq,qu⟩ := chain_four p q u pr.one_lt qr.one_lt hi few
    exact Or.inr ⟨p,pr,by rw [eq,ku,← qu,← pq]; ring⟩
  · have count (p : ℕ) (pr : p.Prime) (i : ℕ) : (p^i).divisors.card = i+1 := by
      rw [Nat.divisors_prime_pow pr,card_map,card_range]
    rintro (⟨p,q,pr,qr,rfl⟩|⟨p,pr,rfl⟩)
    · by_cases eq : p = q
      · subst q
        rw [←pow_two,count _ pr]
        decide
      have p2 : p.divisors.card = 2 := by simpa using count p pr 1
      have q2 : q.divisors.card = 2 := by simpa using count q qr 1
      rw [((Nat.coprime_primes pr qr).mpr eq).card_divisors_mul,p2,q2]
    · rw [count _ pr]

/-- A complete local test, including r = 0. Values are doubled. -/
lemma local_test (r : ℕ) :
    let m := 8*r+1
    let S := m.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3)
    let A := ∀ p ∈ m.primeFactors, p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p)
    let C := 1 < m ∧ ¬m.Prime
    let Q := r.sqrt ^ 2 = r
    let F := (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q) ∨ (∃ p : ℕ, p.Prime ∧ m = p^3)
    let B := ∀ p ∈ S, ∀ q ∈ S, ¬p*q ∣ m
    let chi : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1
      else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0
    let sq : ℕ → ℤ := fun k => if k.sqrt ^ 2 = k then 1 else 0
    let v := (∑ d ∈ m.divisors, chi d) + sq m - 2 * sq r
    (v = 0 ∨ v = 2 ∨ 4 ≤ v) ∧
    (2 ≤ v ↔ (Q ∧ C) ∨ (¬Q ∧ A)) ∧
    (v = 2 ↔ (Q ∧ C ∧ F) ∨ (¬Q ∧ A ∧ B)) := by
  intro m S A C Q F B chi sq v
  have mo : Odd m := ⟨4*r, by unfold m; ring⟩
  have nz : m ≠ 0 := Nat.succ_ne_zero _
  let D := ∏ p ∈ S, (m.factorization p + 1)
  have pos : 1 ≤ D := prod_pos fun _ _ => Nat.succ_pos _
  have sub : S ⊆ m.primeFactors := filter_subset _ _
  have val := character_sum m mo
  by_cases ok : A
  · have even_out (p : ℕ) (hp : p ∈ m.primeFactors) (h : p ∉ S) :
        Even (m.factorization p) := by
      have odd := Nat.odd_iff.mp (mo.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
      have no : ¬(p % 8 = 1 ∨ p % 8 = 3) := fun s => h (mem_filter.mpr ⟨hp,s⟩)
      exact ok _ hp (by omega)
    have eq : (∑ d ∈ m.divisors, chi d) = (D : ℤ) := val.trans (if_pos ok)
    have wt := weight_odd m nz S sub even_out
    let w : ℤ := D + sq m
    obtain ⟨z,a,b,lo,mid,hi⟩ := thresholds m D wt
    change w = 2 ↔ _ at a
    change w = 4 ↔ _ at b
    change 2 ≤ w ↔ _ at lo
    change 4 ≤ w ↔ _ at mid
    change 6 ≤ w ↔ _ at hi
    by_cases h : Q
    · have sr : sq r = 1 := if_pos h
      have diff : v = w - 2 := by unfold v w; rw [eq,sr,mul_one]
      have all : S = m.primeFactors := filter_true_of_mem (square_split r h)
      have d : D = m.divisors.card := by
        unfold D
        rw [all, Nat.card_divisors nz]
      have enough : 3 ≤ D ↔ C := by rw [d]; exact many_divisors m nz
      have thin : C ∧ F ↔ 3 ≤ D ∧ D ≤ 4 := by
        constructor
        · rintro ⟨c,f⟩
          exact ⟨enough.mpr c,d.le.trans ((small_composite m c.1 c.2).mpr f)⟩
        · rintro ⟨l,u⟩
          have c := enough.mp l
          exact ⟨c,(small_composite m c.1 c.2).mp (d.ge.trans u)⟩
      simp only [h,true_and,not_true_eq_false,false_and,or_false]
      rw [thin,← enough,diff]
      refine ⟨?_,?_,?_⟩
      · rcases le_or_gt D 2 with h2|h2
        · exact Or.inl (sub_eq_zero.mpr (a.mpr ⟨pos,h2⟩))
        rcases le_or_gt D 4 with h4|h4
        · right; left; rw [b.mpr ⟨h2,h4⟩]; norm_num
        · right; right; exact (le_sub_iff_add_le).mpr (hi.mpr h4)
      · rw [le_sub_iff_add_le]; exact mid
      · rw [sub_eq_iff_eq_add]; exact b
    · have sr : sq r = 0 := if_neg h
      have diff : v = w := by unfold v w; rw [eq,sr,mul_zero,sub_zero]
      have thin : D ≤ 2 ↔ B := sparse_iff m nz S sub
      simp only [h,false_and,not_false_eq_true,true_and,false_or,ok]
      rw [diff,← thin]
      refine ⟨?_,iff_true_intro (lo.mpr pos),a.trans (and_iff_right pos)⟩
      rcases le_or_gt D 2 with h2|h2
      · exact Or.inr (Or.inl (a.mpr ⟨pos,h2⟩))
      · exact Or.inr (Or.inr (mid.mpr h2))
  · have no : ¬Q := by
      intro h
      apply ok
      intro p hp bad
      have := square_split r h p hp
      omega
    have ns : m.sqrt ^ 2 ≠ m := fun h => ok (fun p hp _ => (square_iff m nz).mp h p hp)
    have eq : (∑ d ∈ m.divisors, chi d) = 0 := val.trans (if_neg ok)
    have vr : v = 0 := by
      have sr : sq r = 0 := if_neg no
      have sm : sq m = 0 := if_neg ns
      unfold v
      rw [eq,sr,sm,mul_zero,add_zero,sub_zero]
    simp [vr,no,ok]

/-- For m congruent to 1 modulo 8 with all inert exponents even,
having fewer than two split factors is equivalent to being an inert
square times either 1 or a single prime congruent to 1 modulo 8. -/
lemma sparse_shape (m : ℕ) (res : m % 8 = 1) :
    let S := m.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3)
    let A := ∀ p ∈ m.primeFactors, p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p)
    (A ∧ ∀ p ∈ S, ∀ q ∈ S, ¬p*q ∣ m) ↔
    ∃ t b : ℕ, m = b * t^2 ∧ (∀ p ∈ t.primeFactors, p % 8 = 5 ∨ p % 8 = 7) ∧
      (b = 1 ∨ b.Prime ∧ b % 8 = 1) := by
  intro S A
  have nz : m ≠ 0 := by omega
  have mo : Odd m := Nat.odd_iff.mpr (by omega)
  have inert (p : ℕ) (hp : p ∈ m.primeFactors) (no : p ∉ S) : p % 8 = 5 ∨ p % 8 = 7 := by
    have h := Nat.odd_iff.mp (mo.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
    have : ¬ (p % 8 = 1 ∨ p % 8 = 3) := fun s => no (mem_filter.mpr ⟨hp,s⟩)
    omega
  constructor
  · rintro ⟨good,avoid⟩
    have decomp : ∃ b k : ℕ, m = b*k ∧ (b = 1 ∨ b ∈ S) ∧
        ∀ p ∈ k.primeFactors, p ∉ S := by
      by_cases h : S.Nonempty
      · obtain ⟨b,hb⟩ := h
        obtain ⟨k,hk⟩ := (Nat.mem_primeFactors.mp (mem_filter.mp hb).1).2.1
        refine ⟨b,k,hk,.inr hb,?_⟩
        intro p hp hps
        apply avoid b hb p hps
        rw [hk]
        exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mem_primeFactors.mp hp).2.1
      · exact ⟨1,m,(one_mul _).symm,.inl rfl,fun p _ hp => h ⟨p,hp⟩⟩
    obtain ⟨b,k,eq,hb,hk⟩ := decomp
    have bn : b ≠ 0 := left_ne_zero_of_mul (eq ▸ nz : b*k ≠ 0)
    have kn : k ≠ 0 := right_ne_zero_of_mul (eq ▸ nz : b*k ≠ 0)
    have fromK (p : ℕ) (hp : p ∈ k.primeFactors) : p ∈ m.primeFactors := by
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pr,d.trans ⟨b,eq.trans (mul_comm b k)⟩,nz⟩
    have sq : k.sqrt^2 = k := by
      apply (square_iff k kn).mpr
      intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have no : ¬ p ∣ b := by
        intro d
        rcases hb with h|h
        · exact pr.not_dvd_one (h ▸ d)
        · have p_eq := (Nat.prime_dvd_prime_iff_eq pr
            (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)).mp d
          exact hk p hp (p_eq.symm ▸ h)
      have he := good p (fromK p hp) (inert p (fromK p hp) (hk p hp))
      rw [eq,Nat.factorization_mul bn kn,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd no,zero_add] at he
      exact he
    refine ⟨k.sqrt,b,by rw [sq,eq],?_,?_⟩
    · intro p hp
      have d : p ∣ k := by
        rw [←sq]
        exact dvd_pow (Nat.mem_primeFactors.mp hp).2.1 (by decide)
      have pk := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,kn⟩
      exact inert p (fromK p pk) (hk p pk)
    · rcases hb with h|h
      · exact .inl h
      right
      refine ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,?_⟩
      have ok : k % 8 = 1 := by
        have root : k.sqrt ∣ k := by
          exact dvd_trans (dvd_pow (dvd_refl k.sqrt) (by decide : 2 ≠ (0:ℕ))) (dvd_of_eq sq)
        have odd := Nat.odd_iff.mp (mo.of_dvd_nat
          (root.trans (show k ∣ m by rw [eq]; exact dvd_mul_left _ _)))
        rw [←sq,Nat.pow_mod]
        have t : k.sqrt % 8 = 1 ∨ k.sqrt % 8 = 3 ∨ k.sqrt % 8 = 5 ∨ k.sqrt % 8 = 7 := by omega
        rcases t with t|t|t|t <;> rw [t]
      rw [eq,Nat.mul_mod,ok,mul_one,Nat.mod_mod] at res
      exact res
  · rintro ⟨t,b,eq,ht,hb⟩
    have nz' : b*t^2 ≠ 0 := eq ▸ nz
    have bn := left_ne_zero_of_mul nz'
    have tn := right_ne_zero_of_mul nz'
    constructor
    · intro p hp pi
      have pr := Nat.prime_of_mem_primeFactors hp
      have no : ¬p ∣ b := by
        intro d
        rcases hb with h|⟨bp,br⟩
        · exact pr.not_dvd_one (h ▸ d)
        · have := (Nat.prime_dvd_prime_iff_eq pr bp).mp d
          omega
      rw [eq,Nat.factorization_mul bn tn,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd no,zero_add,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul,two_mul]
      exact ⟨_,rfl⟩
    · have cop (p : ℕ) (hp : p ∈ S) : p.Coprime (t^2) := by
        have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        apply Nat.Coprime.pow_right
        apply pr.coprime_iff_not_dvd.mpr
        intro d
        have c := ht p (Nat.mem_primeFactors.mpr ⟨pr,d,by intro e; simp [e] at tn⟩)
        have s := (mem_filter.mp hp).2
        omega
      intro p hp q hq d
      rw [eq] at d
      have db := (Nat.coprime_mul_iff_left.mpr ⟨cop p hp,cop q hq⟩).dvd_of_dvd_mul_right d
      have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
      have pd := (dvd_mul_right p q).trans db
      rcases hb with h|⟨bp,_⟩
      · exact pp.not_dvd_one (h ▸ pd)
      have pb := (Nat.prime_dvd_prime_iff_eq pp bp).mp pd
      have ub := Nat.le_of_dvd bp.pos db
      have := qp.one_lt
      have := pp.pos
      nlinarith

/-- Only the first positive summand needs to be tested. If its value
is two, a strictly later positive summand is necessary and sufficient. -/
lemma first_test (n : ℕ) (f : ℕ → ℤ) (values : ∀ x, f x = 0 ∨ f x = 2 ∨ 4 ≤ f x) :
    (4 ≤ ∑ x ∈ range (n+1), if x^3 ≤ n then f x else 0) ↔
    (∃ x : ℕ, x^3 ≤ n ∧ 2 ≤ f x) ∧
    (∀ x : ℕ, x^3 ≤ n → (∀ y < x, ¬2 ≤ f y) → f x = 2 →
      ∃ y : ℕ, x < y ∧ y^3 ≤ n ∧ 2 ≤ f y) := by
  classical
  let g := fun x : ℕ => if x^3 ≤ n then f x else 0
  have mem (x : ℕ) (hx : x^3 ≤ n) : x ∈ range (n+1) := by
    have le : x ≤ x^3 := by
      rcases Nat.eq_zero_or_pos x with rfl | pos
      · decide
      · exact le_self_pow₀ pos (by decide)
    exact mem_range.mpr (by omega)
  have zero (x : ℕ) (h : ¬2 ≤ f x) : f x = 0 := by
    rcases values x with h|h|h <;> omega
  have nonneg (x : ℕ) : 0 ≤ g x := by
    unfold g
    split
    · rcases values x with h|h|h <;> omega
    · exact le_rfl
  change 4 ≤ (∑ x ∈ range (n+1), g x) ↔ _
  constructor
  · intro lower
    constructor
    · by_contra! none
      have z : ∑ x ∈ range (n+1), g x = 0 := by
        refine sum_eq_zero (fun x _ => ?_)
        unfold g
        split
        · next h => exact zero x (not_le.mpr (none x h))
        · rfl
      omega
    · intro x hx first one
      by_contra! none
      have z : (∑ i ∈ range (n+1), g i) = g x := by
        apply sum_eq_single_of_mem x (mem x hx)
        intro y _ ne
        unfold g
        split
        · next hy =>
            apply zero
            rcases lt_or_gt_of_ne ne with h|h
            · exact first y h
            · exact not_le.mpr (none y h hy)
        · rfl
      have gx : g x = 2 := by unfold g; rw [if_pos hx,one]
      omega
  · rintro ⟨ex,more⟩
    let x := Nat.find ex
    obtain ⟨hx,fx⟩ := Nat.find_spec ex
    have ini : ∀ y < x, ¬2 ≤ f y := by
      intro y hy h
      have le : y^3 ≤ n := (Nat.pow_le_pow_left hy.le 3).trans hx
      exact (Nat.find_min ex hy) ⟨le,h⟩
    change x^3 ≤ n at hx
    change 2 ≤ f x at fx
    have gx : g x = f x := if_pos hx
    rcases values x with z|one|two
    · omega
    · obtain ⟨y,lt,hy,fy⟩ := more x hx ini one
      have sub : ({x,y} : Finset ℕ) ⊆ range (n+1) := by
        intro i h
        rcases mem_insert.mp h with rfl|h
        · exact mem _ hx
        · exact (mem_singleton.mp h).symm ▸ mem _ hy
      have le := sum_le_sum_of_subset_of_nonneg (f := g) sub (fun i _ _ => nonneg i)
      rw [sum_insert (by simpa using lt.ne : x ∉ ({y} : Finset ℕ)),sum_singleton,gx,
        show g y = f y from if_pos hy] at le
      omega
    · exact (two.trans gx.ge).trans (single_le_sum (fun i _ => nonneg i) (mem x hx))

/-- An exact arithmetic test for the full sum at each n. It has no
lower cutoff and also handles all seven indices in the conjecture. -/
lemma score_iff (n : ℕ) :
    let chi : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1
      else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0
    let sq : ℕ → ℤ := fun k => if k.sqrt ^ 2 = k then 1 else 0
    let pass : ℕ → Prop := fun r =>
      let m := 8*r+1
      (r.sqrt ^ 2 = r ∧ 1 < m ∧ ¬m.Prime) ∨
      (r.sqrt ^ 2 ≠ r ∧ ∀ p ∈ m.primeFactors,
        p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p))
    let single : ℕ → Prop := fun r =>
      let m := 8*r+1
      (r.sqrt ^ 2 = r ∧ (1 < m ∧ ¬m.Prime) ∧
        ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q) ∨ (∃ p : ℕ, p.Prime ∧ m = p^3))) ∨
      (r.sqrt ^ 2 ≠ r ∧ ∃ t b : ℕ, m = b * t^2 ∧
        (∀ p ∈ t.primeFactors, p % 8 = 5 ∨ p % 8 = 7) ∧ (b = 1 ∨ b.Prime ∧ b % 8 = 1))
    (4 ≤ ∑ x ∈ range (n+1), if x^3 ≤ n then
      let r := n-x^3
      (∑ d ∈ (8*r+1).divisors, chi d) + sq (8*r+1) - 2 * sq r
      else 0) ↔
    (∃ x : ℕ, x^3 ≤ n ∧ pass (n-x^3)) ∧
    ∀ x : ℕ, x^3 ≤ n → (∀ y < x, ¬pass (n-y^3)) → single (n-x^3) →
      ∃ y : ℕ, x < y ∧ y^3 ≤ n ∧ pass (n-y^3) := by
  intro chi sq pass single
  let f := fun x : ℕ =>
    let r := n-x^3
    (∑ d ∈ (8*r+1).divisors, chi d) + sq (8*r+1) - 2 * sq r
  have values (x : ℕ) : f x = 0 ∨ f x = 2 ∨ 4 ≤ f x := (local_test (n-x^3)).1
  have pos (x : ℕ) : 2 ≤ f x ↔ pass (n-x^3) := (local_test (n-x^3)).2.1
  have one (x : ℕ) : f x = 2 ↔ single (n-x^3) := by
    apply (local_test (n-x^3)).2.2.trans
    refine or_congr Iff.rfl (and_congr_right' ?_)
    exact sparse_shape (8*(n-x^3)+1) (by omega)
  have test := first_test n f values
  simp_rw [pos,one] at test
  exact test

/-- None of the new hypotheses strengthens the target. -/
lemma necessary (h : OMA.R_OeisA262813_conjecture_2_R1_H2_R1.H2) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨fun n hn => ((score_iff n).mp (h n hn)).1,?_,?_,?_⟩
  · intro n hn pass x hx first r m sq c form
    exact ((score_iff n).mp (h n hn)).2 x hx first (.inl ⟨sq,c,form⟩)
  · intro n hn pass x hx first r m ns t eq rest
    exact ((score_iff n).mp (h n hn)).2 x hx first
      (.inr ⟨ns,t,1,by rw [one_mul]; exact eq,rest,.inl rfl⟩)
  · intro n hn pass x hx first r m ns t b eq rest pr res
    exact ((score_iff n).mp (h n hn)).2 x hx first
      (.inr ⟨ns,t,b,eq,rest,.inr ⟨pr,res⟩⟩)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA262813_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  apply (score_iff n).mpr
  refine ⟨h1 n hn,?_⟩
  intro x hx first single
  rcases single with ⟨sq,c,form⟩|⟨ns,t,b,eq,rest,hb⟩
  · exact h2 n hn x hx first sq c form
  · rcases hb with rfl|⟨pr,res⟩
    · exact h3 n hn x hx first ns t (by simpa only [one_mul] using eq) rest
    · exact h4 n hn x hx first ns t b eq rest pr res

end OMA.R_OeisA262813_conjecture_2_R1_H2_R1_H2_R1
