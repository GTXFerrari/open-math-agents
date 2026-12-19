import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2
-- Credit: @GTXFerrari

/-!
# The number of children from the valuations at leaves

A simple prime p has at most one simple successor q with p ∣ q+1.
Choose a leaf below each child of q. These leaves must be different.
At most three of their successors can use the fixed terminal primes.
The others are determined by their valuations at 2 and the repeated
primes. The seventh Fermat number bounds the number of coordinates.

For one coordinate choose a child for each distinct positive value.
The resulting d paths cost at least d(d+1)/2 from t or from e r.
Uniform bounds X and Y on these two kinds of separated families give
the degree bound 3 + (X+1)(Y+1)^K. The converse in each case follows
by inclusion. Both uniform bounds remain open.

The setting and the single supplier theorem are from the merged
seventh Fermat number reduction by the contributors to Erdős 1052.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
open Finset Relation


/-- Bound separated paths whose leaves have distinct positive dyadic valuations. -/
def H1 : Prop := ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ F, p.Prime ∧ 2100 ≤ p ∧ p ≠ 3967 ∧ 0 < e p ∧
      (e p = 1 → 5057 ≤ p) ∧ (p % 3 = 2 → Even (e p))) →
    let R := F.filter (fun p => 2 ≤ e p)
    let P := F.filter (fun p => e p = 1)
    (∀ z ∈ R, R.card + 3 ≤ z) →
    (∏ z ∈ R, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (R.card : ℚ)))) ≤ 2101 / 2097 →
    let M := ∏ p ∈ F, p ^ e p
    let U := ∏ p ∈ F, (1 + p ^ e p)
    let t := U.factorization 2
    let a := 29 + t
    let D := 2 ^ a + 1
    t % 256 = 99 → 536977087 * M = 2 ^ 29 * U + U / 2 ^ t →
    (∃ z ∈ R, z % 3 = 2 ∧ z % 512 = 1 ∧ z ∣ Nat.fermatNumber 7 ∧ z ∣ D) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ), ∃ p ∈ F, Odd (e p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ e p) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1 + p ^ e p).factorization 2))).card) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → 2 * p ≤ q + 1 ∧
      (q % 4 = 3 → 8 * p ≤ q + 1) ∧ (q % 8 = 3 → 20 * p ≤ q + 1)) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → Even ((q + 1).factorization 2) →
      let v := (q + 1).factorization 2
      ∃ r ∈ R, r % 3 = 2 ∧ r ≠ p ∧ r ∣ q + 1 ∧ Odd ((ordCompl[2] (q + 1)).factorization r) ∧
        2 ^ v * p * r ≤ q + 1 ∧ (2100 * 2 ^ v) * p ≤ q + 1) →
    ∀ q ∈ P, ¬ Even ((q + 1).factorization 2) →
      ∀ (T : Finset ℕ) (f : ℕ → ℕ), T ⊆ P.filter (fun p => p ∣ q + 1) →
      (∀ p ∈ T, f p ∈ P ∧ (∀ s ∈ P, ¬s ∣ f p + 1) ∧
        ReflTransGen (fun a b : ℕ => a ∈ P ∧ b ∈ P ∧ a ∣ b + 1) (f p) p ∧
        (f p + 1).Coprime 536977087 ∧ 0 < (f p + 1).factorization 2) →
      Set.InjOn (fun p => (f p + 1).factorization 2) ↑T →
      T.card * (T.card + 1) ≤ 2 * t → T.card ≤ B

/-- Bound separated paths whose leaves have distinct positive valuations at one repeated prime. -/
def H2 : Prop := ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ F, p.Prime ∧ 2100 ≤ p ∧ p ≠ 3967 ∧ 0 < e p ∧
      (e p = 1 → 5057 ≤ p) ∧ (p % 3 = 2 → Even (e p))) →
    let R := F.filter (fun p => 2 ≤ e p)
    let P := F.filter (fun p => e p = 1)
    (∀ z ∈ R, R.card + 3 ≤ z) →
    (∏ z ∈ R, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (R.card : ℚ)))) ≤ 2101 / 2097 →
    let M := ∏ p ∈ F, p ^ e p
    let U := ∏ p ∈ F, (1 + p ^ e p)
    let t := U.factorization 2
    let a := 29 + t
    let D := 2 ^ a + 1
    t % 256 = 99 → 536977087 * M = 2 ^ 29 * U + U / 2 ^ t →
    (∃ z ∈ R, z % 3 = 2 ∧ z % 512 = 1 ∧ z ∣ Nat.fermatNumber 7 ∧ z ∣ D) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ), ∃ p ∈ F, Odd (e p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ e p) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1 + p ^ e p).factorization 2))).card) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → 2 * p ≤ q + 1 ∧
      (q % 4 = 3 → 8 * p ≤ q + 1) ∧ (q % 8 = 3 → 20 * p ≤ q + 1)) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → Even ((q + 1).factorization 2) →
      let v := (q + 1).factorization 2
      ∃ r ∈ R, r % 3 = 2 ∧ r ≠ p ∧ r ∣ q + 1 ∧ Odd ((ordCompl[2] (q + 1)).factorization r) ∧
        2 ^ v * p * r ≤ q + 1 ∧ (2100 * 2 ^ v) * p ≤ q + 1) →
    ∀ q ∈ P, ¬ Even ((q + 1).factorization 2) →
      ∀ r ∈ R,
      ∀ (T : Finset ℕ) (f : ℕ → ℕ), T ⊆ P.filter (fun p => p ∣ q + 1) →
      (∀ p ∈ T, f p ∈ P ∧ (∀ s ∈ P, ¬s ∣ f p + 1) ∧
        ReflTransGen (fun a b : ℕ => a ∈ P ∧ b ∈ P ∧ a ∣ b + 1) (f p) p ∧
        (f p + 1).Coprime 536977087 ∧ 0 < (f p + 1).factorization r) →
      Set.InjOn (fun p => (f p + 1).factorization r) ↑T →
      T.card * (T.card + 1) ≤ 2 * e r → T.card ≤ B

lemma dyadic_necessary (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2) :
    H1 := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,?_⟩
  intro F e hF R P hR w M U t a D ht bal hz hsup hpar hsmall hex q hq hodd T f sub _ _ _
  exact (card_le_card sub).trans (h F e hF hR w ht bal hz hsup hpar hsmall hex q hq hodd)

lemma repeated_necessary (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2) :
    H2 := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,?_⟩
  intro F e hF R P hR w M U t a D ht bal hz hsup hpar hsmall hex q hq hodd r _ T f sub _ _ _
  exact (card_le_card sub).trans (h F e hF hR w ht bal hz hsup hpar hsmall hex q hq hodd)

/-- In a finite increasing forest, the children of q have disjoint
sets of descendants. In particular we can select different leaves. -/
lemma distinct_leaves (P : Finset ℕ)
    (strict : ∀ p ∈ P, ∀ q ∈ P, p ∣ q+1 → p < q)
    (uniq : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ∣ q+1 → p ∣ r+1 → q = r)
    (q : ℕ) (hq : q ∈ P) :
    let C := P.filter fun p => p ∣ q+1
    let edge := fun a b : ℕ => a ∈ P ∧ b ∈ P ∧ a ∣ b+1
    ∃ f : ℕ → ℕ, Set.InjOn f ↑C ∧ ∀ p ∈ C,
      f p ∈ P ∧ (∀ r ∈ P, ¬ r ∣ f p+1) ∧ ReflTransGen edge (f p) p := by
  classical
  intro C edge
  have rise {a b : ℕ} (h : edge a b) : a < b :=
    strict a h.1 b h.2.1 h.2.2
  have one : Relator.RightUnique edge := by
    intro a b c u v
    exact uniq a u.1 b u.2.1 c v.2.1 u.2.2 v.2.2
  have walk {a b : ℕ} (h : ReflTransGen edge a b) : a ≤ b := by
    induction h with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (rise e).le
  have sib {a b : ℕ} (aq : edge a q) (bq : edge b q)
      (path : ReflTransGen edge a b) : a = b := by
    rcases path.cases_head with e|⟨z,az,zb⟩
    · exact e
    · have eq : z = q := one az aq
      subst z
      exact ((rise bq).not_ge (walk zb)).elim
  have find (p : ℕ) (hp : p ∈ P) :
      ∃ l ∈ P, (∀ r ∈ P, ¬ r ∣ l+1) ∧ ReflTransGen edge l p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases h : ∃ r ∈ P, r ∣ p+1
      · obtain ⟨r,hr,d⟩ := h
        obtain ⟨l,hl,leaf,path⟩ := ih r (strict r hr p hp d) hr
        exact ⟨l,hl,leaf,path.tail ⟨hr,hp,d⟩⟩
      · push Not at h
        exact ⟨p,hp,h,.refl⟩
  choose! f hf leaf path using find
  have up {p : ℕ} (h : p ∈ C) : edge p q :=
    ⟨(mem_filter.mp h).1,hq,(mem_filter.mp h).2⟩
  refine ⟨f,?_,fun p h => ⟨hf p (up h).1,leaf p (up h).1,path p (up h).1⟩⟩
  intro p hp r hr eq
  have lp := path p (up hp).1
  rw [eq] at lp
  rcases ReflTransGen.total_of_right_unique one lp (path r (up hr).1) with h|h
  · exact sib (up hp) (up hr) h
  · exact (sib (up hr) (up hp) h).symm

/-- Recover a leaf from a divisor of the fixed constant and its valuation
at each remaining possible prime. The numbers of choices multiply. -/
lemma vector_bound (C R : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f ↑C)
    (B : ℕ) (b0 : 0 < B)
    (out : ∀ p ∈ C, ∀ r : ℕ, r ≠ 2 → r ∉ R →
      (f p + 1).factorization r ≤ B.factorization r)
    (X Y : ℕ)
    (two : (C.image (fun p => (f p + 1).factorization 2)).card ≤ X)
    (other : ∀ r ∈ R, (C.image (fun p => (f p + 1).factorization r)).card ≤ Y) :
    C.card ≤ B.divisors.card * X * Y ^ R.card := by
  classical
  let S := fun r : ℕ => C.image fun p => (f p + 1).factorization r
  let tag : ↥C → (↥B.divisors × ↥(S 2)) × ((r : ↥R) → ↥(S r.val)) := fun p =>
    ((⟨(f p.val+1).gcd B, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,b0.ne'⟩⟩,
      ⟨_,mem_image_of_mem _ p.property⟩), fun _ => ⟨_,mem_image_of_mem _ p.property⟩)
  have uniq : Function.Injective tag := by
    intro p q h
    apply Subtype.ext
    apply inj p.property q.property
    suffices f p.val + 1 = f q.val + 1 from Nat.add_right_cancel this
    apply Nat.eq_of_factorization_eq (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    intro r
    by_cases h2 : r = 2
    · subst r
      exact congrArg (fun a => a.1.2.val) h
    by_cases hr : r ∈ R
    · exact congrArg (fun a => (a.2 ⟨r,hr⟩).val) h
    have e : (f p.val+1).gcd B = (f q.val+1).gcd B := congrArg (fun a => a.1.1.val) h
    have he := congrArg (fun n : ℕ => n.factorization r) e
    simp only [Nat.factorization_gcd (Nat.succ_ne_zero _) b0.ne', Finsupp.inf_apply,
      inf_eq_left.mpr (out _ p.property r h2 hr), inf_eq_left.mpr (out _ q.property r h2 hr)] at he
    exact he
  have h := Fintype.card_le_of_injective tag uniq
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi] at h
  simp only [Fintype.card_coe] at h
  have bound := Finset.prod_le_pow_card univ (fun r : ↥R => (S r.val).card)
    Y (fun r _ => other _ r.property)
  rw [card_univ,Fintype.card_coe] at bound
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ two) bound)

/-- Distinct nonnegative integers of cardinality d cost at least
0 + 1 + ... + (d-1) in total. -/
lemma triangular_cost (s : Finset ℕ) : s.card * (s.card - 1) ≤ 2 * ∑ k ∈ s, k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let m := s.max' hs
      have hm : m ∈ s := s.max'_mem hs
      have small := ih (s.erase m) (erase_ssubset hm)
      have bound : s.card ≤ m+1 := by
        rw [← card_range (m+1)]
        exact card_le_card fun k hk => mem_range.mpr (Nat.lt_succ_of_le (s.le_max' k hk))
      rw [← card_erase_add_one hm, ← add_sum_erase s (fun k => k) hm]
      rw [← card_erase_add_one hm] at bound
      have le : (s.erase m).card ≤ m := Nat.le_of_succ_le_succ bound
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_le_iff_le_add] at small
      rw [Nat.add_sub_cancel]
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp hs]


/-- It suffices to consider children separated by a single valuation. -/
lemma image_test (C : Finset ℕ) (g : ℕ → ℕ) (b : ℕ)
    (h : ∀ T ⊆ C, Set.InjOn g ↑T → T.card ≤ b) : (C.image g).card ≤ b := by
  classical
  let S := C.image g
  have lift (y : ℕ) (hy : y ∈ S) : ∃ p ∈ C, g p = y := mem_image.mp hy
  choose! k hk inv using lift
  have ki : Set.InjOn k ↑S := by
    intro x hx y hy e
    exact (inv x hx).symm.trans ((congrArg g e).trans (inv y hy))
  change S.card ≤ b
  rw [← card_image_of_injOn ki]
  apply h
  · intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact hk _ hy
  · intro p hp q hq e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    exact congrArg k ((inv x hx).symm.trans (e.trans (inv y hy)))

/-- At most three selected leaves can use a terminal prime. Each such
prime occurs only once in the entire product, across all components. -/
lemma prune (C : Finset ℕ) (f : ℕ → ℕ) (T : ℕ)
    (cop : Nat.Coprime 536977087 T)
    (dv : (∏ p ∈ C, (f p + 1)) ∣ 536977087 * T) :
    C.card ≤ (C.filter (fun p => (f p + 1).Coprime 536977087)).card + 3 := by
  classical
  let A := fun r : ℕ => C.filter fun p => r ∣ f p + 1
  have once (r : ℕ) (hr : r ∣ 536977087) (sq : ¬r^2 ∣ 536977087) :
      (A r).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pc,pd⟩ := mem_filter.mp hp
    obtain ⟨qc,qd⟩ := mem_filter.mp hq
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ C := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact pc
      · exact (mem_singleton.mp ha).symm ▸ qc
    have both := (prod_dvd_prod_of_subset _ _ (fun i => f i + 1) sub).trans dv
    rw [prod_insert (by simpa using ne : p ∉ ({q} : Finset ℕ)), prod_singleton] at both
    apply sq
    apply ((Nat.Coprime.of_dvd_left hr cop).pow_left 2).dvd_of_dvd_mul_right
    rw [pow_two]
    exact (Nat.mul_dvd_mul pd qd).trans both
  have cover : (C.filter (fun p => ¬(f p + 1).Coprime 536977087)) ⊆
      A 223 ∪ A 607 ∪ A 3967 := by
    intro p hp
    obtain ⟨pc,bad⟩ := mem_filter.mp hp
    change ¬(f p + 1).Coprime (223 * 607 * 3967) at bad
    simp only [A,mem_union,mem_filter,pc,true_and]
    by_contra! h
    exact bad (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨((show Nat.Prime 223 by norm_num).coprime_iff_not_dvd.mpr h.1.1).symm,
       ((show Nat.Prime 607 by norm_num).coprime_iff_not_dvd.mpr h.1.2).symm⟩,
      ((show Nat.Prime 3967 by norm_num).coprime_iff_not_dvd.mpr h.2).symm⟩)
  have ub := (card_le_card cover).trans (card_union_le _ _)
  have aux := card_union_le (A 223) (A 607)
  have a := once 223 (by decide) (by decide)
  have b := once 607 (by decide) (by decide)
  have c := once 3967 (by decide) (by decide)
  have := card_filter_add_card_filter_not (s := C) (fun p => (f p + 1).Coprime 536977087)
  omega

/-- A leaf that uses no terminal prime has no prime factor of its
successor outside 2 and the repeated primes. -/
lemma leaf_support (F : Finset ℕ) (e : ℕ → ℕ)
    (valid : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ 0 < e q)
    (t y : ℕ) (dv : y ∣ 536977087 * (2^t * ∏ q ∈ F, q ^ e q))
    (cop : y.Coprime 536977087)
    (leaf : ∀ r ∈ F.filter (fun p => e p = 1), ¬r ∣ y)
    (r : ℕ) (r2 : r ≠ 2) (nr : r ∉ F.filter (fun p => 2 ≤ e p)) :
    y.factorization r = 0 := by
  by_cases rp : Nat.Prime r
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro dy
    rcases rp.dvd_mul.mp (dy.trans (cop.dvd_of_dvd_mul_left dv)) with h|h
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
    obtain ⟨q,hq,dq⟩ := (rp.prime.dvd_finsetProd_iff _).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq rp (valid q hq).1).mp (rp.dvd_of_dvd_pow dq)
    subst q
    have one : e r = 1 := by
      have pos := (valid r hq).2.2
      have : ¬2 ≤ e r := fun he => nr (mem_filter.mpr ⟨hq,he⟩)
      omega
    exact leaf r (mem_filter.mpr ⟨hq,one⟩) dy
  · exact Nat.factorization_eq_zero_of_not_prime _ rp

/-- If the selected valuations are positive and distinct, their sum
is at least 1 + ... + d. Apply triangular_cost after adjoining zero. -/
lemma positive_cost (C : Finset ℕ) (f : ℕ → ℕ) (U : ℕ) (pos : U ≠ 0)
    (dv : (∏ p ∈ C, (f p + 1)) ∣ U) (r : ℕ)
    (nz : ∀ p ∈ C, 0 < (f p + 1).factorization r)
    (sep : Set.InjOn (fun p => (f p + 1).factorization r) ↑C) :
    C.card * (C.card+1) ≤ 2 * U.factorization r := by
  let g := fun p => (f p + 1).factorization r
  have zero : 0 ∉ C.image g := by
    intro h
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    exact (nz p hp).ne' e
  have h := triangular_cost (insert 0 (C.image g))
  rw [card_insert_of_notMem zero, card_image_of_injOn sep, Nat.add_sub_cancel,
    sum_insert zero, zero_add, sum_image sep, mul_comm (C.card+1)] at h
  have le := (Nat.factorization_le_iff_dvd (by positivity) pos).mpr dv
  have hle := Finsupp.le_def.mp le r
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero (f p))] at hle
  exact h.trans (Nat.mul_le_mul_left 2 hle)

/-- Pass from separated subfamilies to the total number of values,
allowing also the value zero. -/
lemma count_values (G : Finset ℕ) (f : ℕ → ℕ) (U : ℕ) (pos : U ≠ 0)
    (dv : (∏ p ∈ G, (f p + 1)) ∣ U) (r u X : ℕ) (budget : U.factorization r ≤ u)
    (test : ∀ T ⊆ G, (∀ p ∈ T, 0 < (f p + 1).factorization r) →
      Set.InjOn (fun p => (f p + 1).factorization r) ↑T →
      T.card * (T.card+1) ≤ 2*u → T.card ≤ X) :
    (G.image (fun p => (f p + 1).factorization r)).card ≤ X + 1 := by
  let g := fun p => (f p + 1).factorization r
  let C := G.filter (fun p => 0 < g p)
  have sub : G.image g ⊆ insert 0 (C.image g) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    rcases Nat.eq_zero_or_pos (g p) with z|nz
    · exact mem_insert.mpr (.inl z)
    · exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr ⟨hp,nz⟩)))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ _))
  apply image_test C g
  intro T hT sep
  have tg : T ⊆ G := hT.trans (filter_subset _ _)
  have nz : ∀ p ∈ T, 0 < g p := fun _ hp => (mem_filter.mp (hT hp)).2
  have td := (prod_dvd_prod_of_subset _ _ (fun p => f p + 1) tg).trans dv
  exact test T tg nz sep ((positive_cost T f U pos td r nz sep).trans (Nat.mul_le_mul_left _ budget))

/-- A repeated prime can contribute at most its exponent in M. -/
lemma repeated_budget (F : Finset ℕ) (e : ℕ → ℕ)
    (valid : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ 0 < e q)
    (absent : ∀ q ∈ F, ¬q ∣ 536977087)
    (U t : ℕ) (pos : U ≠ 0) (dv : U ∣ 536977087 * (2^t * ∏ q ∈ F, q ^ e q))
    (r : ℕ) (hr : r ∈ F) : U.factorization r ≤ e r := by
  have rp := (valid r hr).1
  have nz (q : ℕ) (hq : q ∈ F) : q ^ e q ≠ 0 := pow_ne_zero _ (valid q hq).1.ne_zero
  have np : (∏ q ∈ F, q ^ e q) ≠ 0 := prod_ne_zero_iff.mpr nz
  have nt : ¬ r ∣ 2^t := fun h =>
    (valid r hr).2.1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  have le := (Nat.factorization_le_iff_dvd pos (by positivity)).mpr dv
  have h := Finsupp.le_def.mp le r
  rw [Nat.factorization_mul (by decide : 536977087 ≠ (0 : ℕ)) (by positivity),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (absent r hr), zero_add,
      Nat.factorization_mul (by positivity) np, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nt,zero_add,
      Nat.factorization_prod_apply nz, sum_eq_single_of_mem r hr, Nat.factorization_pow_self rp] at h
  · exact h
  · intro q hq ne
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => ne
      ((Nat.prime_dvd_prime_iff_eq rp (valid q hq).1).mp (rp.dvd_of_dvd_pow d)).symm)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1

/-- The seventh Fermat number fixes an upper bound independent of the data. -/
lemma repeated_cap (R : Finset ℕ) (size : ∀ z ∈ R, R.card+3 ≤ z)
    (weight : (∏ z ∈ R, (((z : ℚ)+1) / ((z : ℚ)-2-(R.card : ℚ)))) ≤ 2101/2097)
    (z : ℕ) (zr : z ∈ R) (dz : z ∣ Nat.fermatNumber 7) :
    R.card ≤ (4 * Nat.fermatNumber 7) / 2101 := by
  have h := fseven_repeated_cost size weight zr
  have hz := Nat.le_of_dvd (show 0 < Nat.fermatNumber 7 by
    unfold Nat.fermatNumber
    exact Nat.succ_pos _) dz
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2101)).mpr
  omega

/-- Recover the product identity, without a quotient. -/
lemma balance_of_scalar {M U t : ℕ} (pos : 0 < U) (ht : t = U.factorization 2)
    (scalar : 536977087 * M = 2^29 * U + U / 2^t) :
    (2^(29+t)+1) * U = 536977087 * 2^t * M := by
  have dv : 2^t ∣ U := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr ht.le
  calc
    _ = 2^29 * 2^t * U + U := by rw [pow_add,add_mul,one_mul]
    _ = 2^29 * 2^t * U + U / 2^t * 2^t := by rw [Nat.div_mul_cancel dv]
    _ = (2^29 * U + U / 2^t) * 2^t := by ring
    _ = _ := by rw [← scalar]; ring

lemma unique_successor {F : Finset ℕ} {e : ℕ → ℕ} {D t : ℕ}
    (valid : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ 0 < e q) (dp : 0 < D)
    (absent : ∀ q ∈ F, ¬q ∣ 536977087)
    (balance : D * (∏ q ∈ F, (1 + q^e q)) = 536977087 * 2^t * (∏ q ∈ F, q^e q)) :
    let P := F.filter (fun q => e q = 1)
    ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ∣ q+1 → p ∣ r+1 → q = r := by
  intro P p hp q hq r hr pq pr
  obtain ⟨pf,pe⟩ := mem_filter.mp hp
  obtain ⟨qf,qe⟩ := mem_filter.mp hq
  obtain ⟨rf,re⟩ := mem_filter.mp hr
  have a : p ∣ 1 + q ^ e q := by simpa only [qe,pow_one,add_comm 1 q] using pq
  have b : p ∣ 1 + r ^ e r := by simpa only [re,pow_one,add_comm 1 r] using pr
  rcases f7_simple_source valid dp (by decide : 0 < 536977087) absent balance pf pe
    with ⟨_,_,no⟩|⟨_,y,_,_,_,uniq,_⟩
  · exact (no q qf a).elim
  · exact (uniq q qf a).trans (uniq r rf b).symm

/-- Products of successors of distinct simple leaves divide U. -/
lemma product_of_leaves (F : Finset ℕ) (e : ℕ → ℕ) (C : Finset ℕ)
    (f : ℕ → ℕ) (inj : Set.InjOn f ↑C)
    (inside : ∀ p ∈ C, f p ∈ F.filter (fun q => e q = 1)) :
    (∏ p ∈ C, (f p + 1)) ∣ ∏ q ∈ F, (1 + q ^ e q) := by
  have sub : C.image f ⊆ F := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (inside _ hp)).1
  have h := prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ e q) sub
  rw [prod_image inj] at h
  refine dvd_trans (dvd_of_eq ?_) h
  refine prod_congr rfl (fun p hp => ?_)
  rw [(mem_filter.mp (inside _ hp)).2, pow_one,add_comm]

/-- Every child has a different leaf, at most three of which use a
terminal prime. The remaining leaves inject into a bounded product. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  classical
  rintro ⟨X,hx⟩ ⟨Y,hy⟩
  let K := (4 * Nat.fermatNumber 7) / 2101
  refine ⟨(X+1) * (Y+1)^K + 3,?_⟩
  intro F e hF R P hR w M U t a D ht bal hz hsup hpar hsmall hex q hq hodd
  have valid : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ 0 < e p := by
    intro p hp
    have h := hF p hp
    exact ⟨h.1, by have := h.2.1; omega, h.2.2.2.1⟩
  have absent : ∀ p ∈ F, ¬p ∣ 536977087 := by
    intro p hp
    have h := hF p hp
    exact fseven_no_terminal h.1 h.2.1 h.2.2.1
  have upos : 0 < U := prod_pos (fun p _ => Nat.add_pos_left Nat.one_pos _)
  have balance : D * U = 536977087 * 2^t * M := balance_of_scalar upos rfl bal
  have divU : U ∣ 536977087 * (2^t * M) := by
    rw [← mul_assoc, ← balance]
    exact dvd_mul_left _ _
  have cp : Nat.Coprime 536977087 (2^t * M) := by
    apply Nat.coprime_mul_iff_right.mpr
    refine ⟨Nat.Coprime.pow_right _ (by decide), Nat.coprime_prod_right_iff.mpr ?_⟩
    intro p hp
    exact ((valid p hp).1.coprime_iff_not_dvd.mpr (absent p hp)).symm.pow_right _
  have strict : ∀ p ∈ P, ∀ y ∈ P, p ∣ y+1 → p < y := by
    intro p hp y hy d
    have lo := (hF p (mem_filter.mp hp).1).2.1
    have b := (hsmall p hp y hy d).1
    omega
  have unique := unique_successor valid (show 0 < D from Nat.succ_pos _) absent balance
  let C := P.filter (fun p => p ∣ q + 1)
  obtain ⟨f,inj,path⟩ := distinct_leaves P strict unique q hq
  have all : (∏ p ∈ C, (f p + 1)) ∣ U :=
    product_of_leaves F e C f inj (fun p hp => (path p hp).1)
  let G := C.filter (fun p => (f p + 1).Coprime 536977087)
  have gc : G ⊆ C := filter_subset _ _
  have prodG := (prod_dvd_prod_of_subset G C (fun p => f p + 1) gc).trans all
  have out : ∀ p ∈ G, ∀ r : ℕ, r ≠ 2 → r ∉ R →
      (f p + 1).factorization r ≤ Nat.factorization 1 r := by
    intro p hp r r2 nr
    have dv := (dvd_prod_of_mem (fun p => f p + 1) hp).trans (prodG.trans divU)
    rw [leaf_support F e valid t _ dv (mem_filter.mp hp).2 (path _ (gc hp)).2.1 r r2 nr]
    exact Nat.zero_le _
  have x : (G.image (fun p => (f p + 1).factorization 2)).card ≤ X + 1 := by
    apply count_values G f U upos.ne' prodG 2 t X le_rfl
    intro T tg nz sep cost
    refine hx F e hF hR w ht bal hz hsup hpar hsmall hex q hq hodd T f
      (tg.trans gc) ?_ sep cost
    intro p hp
    obtain ⟨a,b,c⟩ := path p (gc (tg hp))
    exact ⟨a,b,c,(mem_filter.mp (tg hp)).2,nz p hp⟩
  have y : ∀ r ∈ R, (G.image (fun p => (f p + 1).factorization r)).card ≤ Y + 1 := by
    intro r hr
    have budget := repeated_budget F e valid absent U t upos.ne' divU r (mem_filter.mp hr).1
    apply count_values G f U upos.ne' prodG r (e r) Y budget
    intro T tg nz sep cost
    refine hy F e hF hR w ht bal hz hsup hpar hsmall hex q hq hodd r hr T f
      (tg.trans gc) ?_ sep cost
    intro p hp
    obtain ⟨a,b,c⟩ := path p (gc (tg hp))
    exact ⟨a,b,c,(mem_filter.mp (tg hp)).2,nz p hp⟩
  have v := vector_bound G R f (inj.mono gc) 1 Nat.one_pos out (X+1) (Y+1) x y
  rw [Nat.divisors_one, card_singleton, one_mul] at v
  obtain ⟨z,zr,_,_,dz,_⟩ := hz
  have rk : R.card ≤ K := repeated_cap R hR w z zr dz
  have pow := Nat.pow_le_pow_right (Nat.succ_pos Y) rk
  exact (prune C f _ cp (all.trans divU)).trans
    (Nat.add_le_add_right (v.trans (Nat.mul_le_mul_left _ pow)) 3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
