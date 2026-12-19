import OMAReductions.R_oeis_a276464_R1_H2_R1

-- Reduction oeis-a276464.R1.H2.R1.H1.R1 of step oeis-a276464.R1.H2.R1.H1
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a276464_R1_H2_R1_H1_R1

/-!
Classify the Pell branch, then discard whole congruence classes in a
binary tree.  A node at depth s fixes the lowest s+2 bits of every value
below it. At a leaf we check 128 bits. The remaining estimates concern
binary digit sums of two individual sequences at logarithmic precision.
-/

-- The next two declarations inline the Lucas number in the source.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e01f9a2bf1bd6db2ca523df72cfc8581b7f8ae1/reductions/oeis-a130633.R1.H2.R1.lean#L16-L23 (via LTS Wiki)
private theorem determinant_step (n : ℕ) :
    (2 : ℤ) * Nat.fib (n+2) = 3 * Nat.fib n + (2 * (Nat.fib (n+1) : ℤ) - Nat.fib n) ∧
    2 * (2 * (Nat.fib (n+2+1) : ℤ) - Nat.fib (n+2)) = 5 * Nat.fib n + 3 * (2 * (Nat.fib (n+1) : ℤ) - Nat.fib n) := by
  rw [show n+2+1 = (n+1)+2 by omega, Nat.fib_add_two (n := n+1)]
  rw [show n+1+1 = n+2 by omega, Nat.fib_add_two (n := n)]
  push_cast
  constructor <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e01f9a2bf1bd6db2ca523df72cfc8581b7f8ae1/reductions/oeis-a130633.R1.H2.R1.lean#L26-L73 (via LTS Wiki)
theorem negative_pell_fib (x : ℕ) (hx : 0 < x) (y : ℤ) (hy : 0 ≤ y)
    (he : y^2 - 5*(x:ℤ)^2 = -4) :
    ∃ n : ℕ, Odd n ∧ x = Nat.fib n ∧ y = 2 * (Nat.fib (n+1) : ℤ) - Nat.fib n := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx1 : x = 1
    · subst x
      have hy1 : y = 1 := by
        norm_num at he
        nlinarith
      exact ⟨1, by decide, by decide, by rw [hy1]; decide⟩
    have hx2 : (2 : ℤ) ≤ x := by omega
    have hlo : 2*(x:ℤ) ≤ y := by
      by_contra! h
      have hp := mul_pos (show 0 < 2*(x:ℤ)-y by omega) (show 0 < 2*(x:ℤ)+y by omega)
      nlinarith [mul_nonneg (show 0 ≤ (x:ℤ)-2 by omega) (show 0 ≤ (x:ℤ)+2 by omega)]
    have hhi : y < 3*(x:ℤ) := by
      by_contra! h
      have hp := mul_nonneg (show 0 ≤ y-3*(x:ℤ) by omega) (show 0 ≤ y+3*(x:ℤ) by omega)
      nlinarith
    have modtable : ∀ a b : ZMod 2, b^2 - 5*a^2 = 0 → a = b := by decide
    have he' := congrArg (fun z : ℤ => (z : ZMod 2)) he
    push_cast at he'
    have hab := modtable (x:ZMod 2) (y:ZMod 2) (by simpa only [show (-(4:ZMod 2)) = 0 by decide] using he')
    have hd : (x:ℤ) % 2 = y % 2 := by
      exact Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ((y:ℤ)-x) 2).mp (by
        push_cast
        rw [hab, sub_self]))
    let u := (3*(x:ℤ)-y)/2
    let v := (3*y-5*(x:ℤ))/2
    have hu : 2*u = 3*(x:ℤ)-y := by dsimp [u]; omega
    have hv : 2*v = 3*y-5*(x:ℤ) := by dsimp [v]; omega
    have hux : 0 < u ∧ u < x := by omega
    have hv0 : 0 ≤ v := by omega
    have hP : v^2 - 5*u^2 = -4 := by
      have h₁ := congrArg (fun z : ℤ => z^2) hu
      have h₂ := congrArg (fun z : ℤ => z^2) hv
      have h₃ : 4*(v^2 - 5*u^2 + 4) = 0 := by
        linear_combination h₂ - 5*h₁ + 4*he
      linarith
    have hc : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have hPn : v^2 - 5*(u.toNat:ℤ)^2 = -4 := hc ▸ hP
    obtain ⟨n, hn, hnf, hnv⟩ := ih u.toNat (by omega) (by omega) v hv0 hPn
    have hnf' : u = (Nat.fib n:ℤ) := by omega
    have hn₂ := determinant_step n
    refine ⟨n+2, hn.add_even (by decide), ?_, ?_⟩
    · omega
    · omega

theorem step_six (n : ℕ) : Nat.fib (n+6) = 5*Nat.fib n + 8*Nat.fib (n+1) := by
  have e (m : ℕ) := @Nat.fib_add_two m
  rw [e (n+4), e (n+3), e (n+2), e (n+1), e n]
  ring

theorem double_step {d p q : ℕ}
    (h : ∀ i, Nat.fib (i+d) = p*Nat.fib i + q*Nat.fib (i+1)) (n : ℕ) :
    Nat.fib (n + 2*d) =
      (p*p+q*q)*Nat.fib n + q*(2*p+q)*Nat.fib (n+1) := by
  rw [show n+2*d = n+d+d by omega, h, h n,
    show n+d+1 = n+1+d by omega, h, Nat.fib_add_two (n := n)]
  ring

/-- The coefficient of the identity has exact 2-adic order s+2 after
subtracting one; the off-diagonal coefficient is divisible by twice that power. -/
theorem shift (s : ℕ) :
    ∃ a b : ℕ, Odd a ∧ Even b ∧ ∀ n : ℕ,
      Nat.fib (n+6*2^s) = (1+2^(s+2)*a)*Nat.fib n + 2^(s+2)*b*Nat.fib (n+1) := by
  induction s with
  | zero => exact ⟨1, 2, by decide, by decide, step_six⟩
  | succ s ih =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    have he : Even (2^(s+1) : ℕ) := by rw [pow_succ]; exact (even_two.mul_left _)
    refine ⟨a+2^(s+1)*(a*a+b*b), b+2^(s+1)*(b*(2*a+b)),
      ha.add_even (he.mul_right _), hb.add (he.mul_right _), ?_⟩
    intro n
    rw [show 6*2^s.succ = 2*(6*2^s) by rw [pow_succ]; ring, double_step h]
    ring

theorem lift_digit (s n : ℕ) (h : Odd (Nat.fib n)) :
    Nat.fib (n+6*2^s) ≡ Nat.fib n + 2^(s+2) [MOD 2^(s+3)] := by
  obtain ⟨a,b,ha,hb,e⟩ := shift s
  obtain ⟨w,hw⟩ := (ha.mul h).add_even (hb.mul_right (Nat.fib (n+1)))
  have z : Nat.fib (n+6*2^s) = Nat.fib n + 2^(s+2) + 2^(s+3)*w := by
    rw [e]
    linear_combination (2:ℕ)^(s+2) * hw
  rw [z]
  exact Nat.add_mul_mod_self_left _ _ _

theorem stable (s n k : ℕ) :
    Nat.fib (n+6*2^s*k) ≡ Nat.fib n [MOD 2^(s+2)] := by
  obtain ⟨a,b,_,_,e⟩ := shift s
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, e]
    refine Nat.ModEq.trans ?_ ih
    generalize Nat.fib (n+6*2^s*k) = x
    rw [show ∀ z : ℕ, (1+2^(s+2)*a)*x + 2^(s+2)*b*z =
        x + 2^(s+2)*(a*x+b*z) by intro; ring]
    exact Nat.add_mul_mod_self_left _ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e01f9a2bf1bd6db2ca523df72cfc8581b7f8ae1/proofs/oeis-a007059.lean#L73-L103 (via LTS Wiki)
private lemma add_eq_or_of_disjoint (a b : ℕ) (h : ∀ j, (a.testBit j && b.testBit j) = false) :
    a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have h0 := h 0
      simp only [Nat.testBit_zero] at h0
      have hsub : ∀ j, ((a / 2).testBit j && (b / 2).testBit j) = false := by
        intro j
        have := h (j + 1)
        simpa [Nat.testBit_succ] using this
      have ih' := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)) (b / 2) hsub
      apply Nat.eq_of_testBit_eq
      intro k
      match k with
      | 0 =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨ha1, hb1⟩
          simp [ha1, hb1] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all <;> omega
      | k + 1 =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_or, ← ih']
        have : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨ha1, hb1⟩
          simp [ha1, hb1] at h0
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hdiv]

private theorem low_mask {x y w : ℕ} (e : x ≡ y [MOD 2^w]) (bits : y &&& (2*y) = 0) :
    (x &&& (2*x)) % 2^w = 0 := by
  have e' := e.mul_left 2
  unfold Nat.ModEq at e e'
  rw [Nat.and_mod_two_pow, e, e', ← Nat.and_mod_two_pow, bits, Nat.zero_mod]

private theorem digit_weight {x : ℕ} (h : x &&& (2*x) = 0) (w : ℕ) :
    2 * (∑ i ∈ Finset.range w, (x.testBit i).toNat) ≤
      ∑ i ∈ Finset.range (w+1), ((3*x).testBit i).toNat := by
  have disj (i : ℕ) : (x.testBit i && (2*x).testBit i) = false := by
    rw [← Nat.testBit_and, h]; simp
  have addbits (i : ℕ) : ((3*x).testBit i).toNat =
      (x.testBit i).toNat + ((2*x).testBit i).toNat := by
    rw [show 3*x = x + 2*x by omega, add_eq_or_of_disjoint _ _ disj, Nat.testBit_or]
    have p := disj i
    cases hx : x.testBit i <;> cases hy : (2*x).testBit i <;> simp_all
  simp_rw [addbits, Finset.sum_add_distrib]
  have sh : (∑ i ∈ Finset.range (w+1), ((2*x).testBit i).toNat) =
      ∑ i ∈ Finset.range w, (x.testBit i).toNat := by
    rw [Finset.sum_range_succ']
    simp [Nat.testBit_succ, Nat.testBit_zero]
  rw [sh, Finset.sum_range_succ]
  omega

/-- Modular matrix-vector product. -/
private theorem prod_mod (p q a b : ℕ) :
    ((p%2^128)*(a%2^128)+(q%2^128)*(b%2^128))%2^128 = (p*a+q*b)%2^128 :=
  ((Nat.mod_modEq p _).mul (Nat.mod_modEq a _)).add
    ((Nat.mod_modEq q _).mul (Nat.mod_modEq b _))

private theorem next_mod (p q a b : ℕ) :
    ((q%2^128)*(a%2^128)+(p%2^128+q%2^128)*(b%2^128))%2^128 =
      (q*a+(p+q)*b)%2^128 :=
  ((Nat.mod_modEq q _).mul (Nat.mod_modEq a _)).add
    (((Nat.mod_modEq p _).add (Nat.mod_modEq q _)).mul (Nat.mod_modEq b _))

private theorem square_mod (p q : ℕ) :
    ((q%2^128)*(2*(p%2^128)+q%2^128))%2^128 = (q*(2*p+q))%2^128 :=
  (Nat.mod_modEq q _).mul (((Nat.mod_modEq p _).mul_left 2).add (Nat.mod_modEq q _))

/-- At level s the node rooted at n represents n+6*2^s*k for 0 ≤ k < 2^t.
The branch with odd k applies the jump matrix pI+qQ once. Both children
use its square as the new jump. No unreduced Fibonacci term is evaluated
by the decision procedure. -/
private theorem sieve
    (go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (leaf : ∀ p q u a b, go 0 p q u a b =
        if (a &&& (2*a))%2^128 = 0 then false else true)
    (fork : ∀ t p q u a b, go (t+1) p q u a b =
        if (a &&& (2*a))%u = 0 then
          let sub := go t ((p*p+q*q)%2^128) ((q*(2*p+q))%2^128) (2*u)
          sub a b && sub ((p*a+q*b)%2^128) ((q*a+(p+q)*b)%2^128)
        else true)
    (t s n p q k : ℕ) (height : s+t ≤ 126) (bound : k < 2^t)
    (jump : ∀ i, Nat.fib (i+6*2^s) = p*Nat.fib i + q*Nat.fib (i+1))
    (cert : go t (p%2^128) (q%2^128) (2^(s+2))
      (Nat.fib n%2^128) (Nat.fib (n+1)%2^128) = true) :
    Nat.fib (n+6*2^s*k) &&& (2*Nat.fib (n+6*2^s*k)) ≠ 0 := by
  intro bad
  induction t generalizing s n p q k with
  | zero =>
    have hk : k = 0 := by simpa using bound
    simp only [hk, mul_zero, add_zero] at bad
    rw [leaf, if_pos (low_mask (Nat.mod_modEq _ _) bad)] at cert
    contradiction
  | succ t ih =>
    have hmod : Nat.fib n % 2^128 ≡ Nat.fib (n+6*2^s*k) [MOD 2^(s+2)] :=
      ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 (by omega))).trans (stable s n k).symm
    rw [fork, if_pos (low_mask hmod bad)] at cert
    dsimp only at cert
    rw [prod_mod, square_mod, show 2*2^(s+2) = (2:ℕ)^(s+1+2) by ring,
      prod_mod, next_mod, Bool.and_eq_true] at cert
    have hstep : 6*2^(s+1) = 2*(6*2^s) := by ring
    have jump' : ∀ i, Nat.fib (i+6*2^(s+1)) =
        (p*p+q*q)*Nat.fib i + q*(2*p+q)*Nat.fib (i+1) := by
      intro i
      rw [hstep]
      exact double_step jump i
    rw [pow_succ] at bound
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show n+6*2^s*(m+m) = n+6*2^(s+1)*m by ring] at bad
      exact ih (s+1) n _ _ m (by omega) (by omega) jump' cert.1 bad
    · have hc := cert.2
      have hnext : Nat.fib (n+6*2^s+1) = q*Nat.fib n + (p+q)*Nat.fib (n+1) := by
        rw [show n+6*2^s+1 = n+1+6*2^s by omega, jump, Nat.fib_add_two (n := n)]
        ring
      rw [← jump n, ← hnext] at hc
      rw [show n+6*2^s*(2*m+1) = n+6*2^s+6*2^(s+1)*m by ring] at bad
      exact ih (s+1) (n+6*2^s) _ _ m (by omega) (by omega) jump' hc bad

set_option maxHeartbeats 0 in
private theorem block31 (k : ℕ) (hk : k < 2^22) :
    Nat.fib (31+6*k) &&& (2*Nat.fib (31+6*k)) ≠ 0 := by
  refine sieve (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ a _ => if (a &&& (2*a)) % 2^128 = 0 then false else true)
      (fun _ next p q u a b =>
        if (a &&& (2*a)) % u = 0 then
          let sub := next ((p*p+q*q)%2^128) ((q*(2*p+q))%2^128) (2*u)
          sub a b && sub ((p*a+q*b)%2^128) ((q*a+(p+q)*b)%2^128)
        else true))
    (by intros; rfl) (by intros; rfl) 22 0 31 5 8 k (by decide) hk step_six ?_
  decide +kernel

set_option maxHeartbeats 0 in
private theorem block35 (k : ℕ) (hk : k < 2^22) :
    Nat.fib (35+6*k) &&& (2*Nat.fib (35+6*k)) ≠ 0 := by
  refine sieve (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ a _ => if (a &&& (2*a)) % 2^128 = 0 then false else true)
      (fun _ next p q u a b =>
        if (a &&& (2*a)) % u = 0 then
          let sub := next ((p*p+q*q)%2^128) ((q*(2*p+q))%2^128) (2*u)
          sub a b && sub ((p*a+q*b)%2^128) ((q*a+(p+q)*b)%2^128)
        else true))
    (by intros; rfl) (by intros; rfl) 22 0 35 5 8 k (by decide) hk step_six ?_
  decide +kernel

/-- Lower estimate at a dyadic scale t for the weight of the low 24t bits.
We can restrict to indices passing the first t+3 bits of the sieve. -/
def H1 : Prop := ∀ t k r : ℕ, 22 ≤ t → 2^t ≤ k → k < 2^(t+1) → (r = 31 ∨ r = 35) →
  let x := Nat.fib (r+6*k)
  (x &&& (2*x)) % 2^(t+3) = 0 →
    8*t < ∑ i ∈ Finset.range (24*t), (x.testBit i).toNat

/-- Upper estimate for the triple, allowing one extra position for the shift. -/
def H2 : Prop := ∀ t k r : ℕ, 22 ≤ t → 2^t ≤ k → k < 2^(t+1) → (r = 31 ∨ r = 35) →
  let x := Nat.fib (r+6*k)
  (x &&& (2*x)) % 2^(t+3) = 0 →
    (∑ i ∈ Finset.range (24*t+1), ((3*x).testBit i).toNat) ≤ 16*t+1

theorem large_index (lo : H1) (hi : H2) (n : ℕ)
    (hn : 1000000 ≤ n) (odd : Odd n) (val : Nat.fib n % 2 = 1)
    (bits : Nat.fib n &&& (2*Nat.fib n) = 0) : False := by
  have excl : n % 6 ≠ 3 := by
    intro eq
    have h : Nat.fib (3+6*(n/6)) % 4 = 2 := stable 0 3 (n/6)
    rw [show 3+6*(n/6) = n by omega] at h
    omega
  obtain ⟨r,k,hr,hk⟩ : ∃ r k : ℕ, (r = 31 ∨ r = 35) ∧ n = r+6*k := by
    rw [Nat.odd_iff] at odd
    by_cases e : n%6 = 1
    · exact ⟨31,(n-31)/6,Or.inl rfl,by omega⟩
    · exact ⟨35,(n-35)/6,Or.inr rfl,by omega⟩
  subst n
  have hbig : 2^22 ≤ k := by
    by_contra! small
    rcases hr with rfl | rfl
    · exact block31 k small bits
    · exact block35 k small bits
  have ne : k ≠ 0 := by omega
  have ht := (Nat.le_log2 ne).2 hbig
  have good : (Nat.fib (r+6*k) &&& (2*Nat.fib (r+6*k))) % 2^(k.log2+3) = 0 := by
    rw [bits, Nat.zero_mod]
  have lower := lo k.log2 k r ht (Nat.log2_self_le ne) Nat.lt_log2_self hr good
  have upper := hi k.log2 k r ht (Nat.log2_self_le ne) Nat.lt_log2_self hr good
  have dbl := digit_weight bits (24*k.log2)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a276464_R1_H2_R1.H1 := by
  intro lo hi x large bits pass y eq
  have odd : x % 2 = 1 := by
    rcases pass with h | h | h | h | h <;> omega
  obtain ⟨n,hn,hx,_⟩ := negative_pell_fib x (by omega) |y| (abs_nonneg y)
    (by rw [sq_abs]; omega)
  subst x
  apply large_index lo hi n _ hn odd bits
  by_contra! lt
  have hlt := (Nat.fib_lt_fib (m := max n 2) (n := 1000000) (le_max_right _ _)).2
    (show max n 2 < 1000000 by omega)
  exact (not_le_of_gt ((Nat.fib_mono (le_max_left n 2)).trans_lt hlt)) large

end OMA.R_oeis_a276464_R1_H2_R1_H1_R1
