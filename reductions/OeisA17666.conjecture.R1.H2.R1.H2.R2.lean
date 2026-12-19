import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1
import Mathlib

-- Reduction OeisA17666.conjecture.R1.H2.R1.H2.R2 of step OeisA17666.conjecture.R1.H2.R1.H2
-- Credit: @GTXFerrari

/-!
# Support constraints on odd multiperfect numbers

For an odd triperfect number divisible by 3 we exclude supports of size
at most nine. A prime power supplying a factor 3 forces a divisor
1 + p + p². A second and third factor force the same sums at p³ and p⁹.
We combine these restrictions with the Euler product for the index.
The product comparison is adapted from @Alewawa's square-index branch.
In the finite upper products we keep small primes and numbers above 23
coprime to 23 factorial. This includes every relevant prime and makes
the finite checks cheap. For comparison, the stronger twelve-prime
bound for odd triperfect numbers is due to M. Kishore, J. Austral.
Math. Soc. A 42 (1987), 173–182, doi 10.1017/S1446788700028184.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R2
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.lean#L20-L26 (via LTS Wiki)
private theorem geometric_parity {p : ℕ} (hp : Odd p) (m : ℕ) :
    (∑ j ∈ range m, p ^ j) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hp.pow (n := m))]
    omega

private theorem geom_three (p t : ℕ) :
    (∑ i ∈ range (3*t), p^i) = (p^2+p+1) * ∑ i ∈ range t, (p^3)^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [pow_succ]
    ring

private theorem three_input {p m : ℕ} (hp : 1 < p) (hm : Odd m)
    (d : 3 ∣ ∑ i ∈ range m, p^i) : p % 3 = 1 ∧ 3 ∣ m := by
  have one : p^m ≡ 1 [MOD 3] := by
    have g := geom_sum_mul_add (p-1) m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at g
    rw [← g]
    exact ((Nat.modEq_zero_iff_dvd.mpr d).mul_right _).add_right 1 |>.trans (by simp [Nat.ModEq])
  have r : p % 3 = 1 := by
    obtain ⟨t,ht⟩ := hm
    rw [ht, pow_add,pow_one,pow_mul] at one
    have cases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases cases with z|o|z
    · have u : p ≡ 0 [MOD 3] := z
      have v := (((Nat.ModEq.refl ((p^2)^t)).mul u).symm.trans one)
      simp [Nat.ModEq] at v
    · exact o
    · have u : p ≡ 2 [MOD 3] := z
      have v : p^2 ≡ 1 [MOD 3] := (u.pow 2).trans (by decide)
      have b := (((v.pow t).mul u).symm.trans one)
      simp [Nat.ModEq] at b
  have a : (∑ i ∈ range m, p^i) ≡ (∑ i ∈ range m, (1:ℕ)^i) [MOD 3] :=
    Nat.ModEq.sum (fun i _ => (show p ≡ 1 [MOD 3] from r).pow i)
  rw [a.dvd_iff (dvd_refl _)] at d
  exact ⟨r,by simpa using d⟩

private theorem next_three {p m d : ℕ} (hp : 1 < p) (hm : Odd m)
    (div : 3*3^d ∣ ∑ i ∈ range m, p^i) :
    p%3=1 ∧ (p^2+p+1) ∣ (∑ i ∈ range m, p^i) ∧
    ∃ t, Odd t ∧ (∑ i ∈ range t, (p^3)^i) ∣ (∑ i ∈ range m, p^i) ∧
      3^d ∣ ∑ i ∈ range t, (p^3)^i := by
  obtain ⟨r,t,rfl⟩ := three_input hp hm ((dvd_mul_right 3 (3^d)).trans div)
  rw [geom_three] at div ⊢
  have exact3 : ∃ u, p^2+p+1 = 3*u ∧ u.Coprime 3 := by
    obtain ⟨j,hj⟩ : ∃ j, p = 3*j+1 := ⟨p/3,by omega⟩
    refine ⟨3*j^2+3*j+1, by rw [hj]; ring, Nat.coprime_comm.mp ?_⟩
    rw [Nat.prime_three.coprime_iff_not_dvd]
    omega
  refine ⟨r,dvd_mul_right _ _,t,(Nat.odd_mul.mp hm).2,dvd_mul_left _ _,?_⟩
  obtain ⟨u,e,co⟩ := exact3
  rw [e,mul_assoc] at div
  have f : (3^d).Coprime u := co.symm.pow_left d
  exact f.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide) div)

/-- Each further factor of three in a prime-power sum forces the next
geometric factor. Use the oddness of the number of terms throughout. -/
private theorem forced {p m : ℕ} (hp : 1 < p) (hm : Odd m) :
    let s := ∑ i ∈ range m, p^i
    (3 ∣ s → p%3=1 ∧ p^2+p+1 ∣ s) ∧
    (9 ∣ s → p^6+p^3+1 ∣ s) ∧
    (27 ∣ s → p^18+p^9+1 ∣ s) := by
  dsimp only
  have h3 : 1 < p^3 := one_lt_pow₀ hp (by decide)
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨r,u,_⟩ := next_three (d:=0) hp hm h
    exact ⟨r,u⟩
  · obtain ⟨_,_,t,ht,st,dt⟩ := next_three (d:=1) hp hm h
    have u := (next_three (d:=0) h3 ht dt).2.1.trans st
    rw [← pow_mul] at u
    exact u
  · obtain ⟨_,_,t,ht,st,dt⟩ := next_three (d:=2) hp hm h
    obtain ⟨_,_,w,hw,sw,dw⟩ := next_three (d:=1) h3 ht dt
    have h9 : 1 < (p^3)^3 := one_lt_pow₀ h3 (by decide)
    have u := (next_three (d:=0) h9 hw dw).2.1.trans (sw.trans st)
    simp only [← pow_mul] at u
    exact u

set_option maxHeartbeats 4000000 in
private theorem residue_check : ∀ q a : Fin 109, q.val.Prime → q.val ≠ 3 →
    ¬ q.val ∣ a.val^18+a.val^9+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem ninth_check : ∀ p : Fin 109, p.val.Prime → p.val % 3=1 →
    let b := p.val^6+p.val^3+1
    let w := b / b.gcd (Nat.factorial 108)
    1 < w ∧ w.Coprime (Nat.factorial 108) := by decide +kernel

private theorem ninth_large {p : ℕ} (hp : p.Prime) (r : p%3=1) (small : p < 109) :
    ∃ q, q.Prime ∧ 109 ≤ q ∧ q ∣ p^6+p^3+1 := by
  obtain ⟨h,c⟩ := ninth_check ⟨p,small⟩ hp r
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd h.ne'
  refine ⟨q,hq,?_,d.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))⟩
  by_contra! lt
  exact hq.ne_one ((Nat.Coprime.coprime_dvd_left d c).eq_one_of_dvd
    ((Nat.Prime.dvd_factorial hq).mpr (by omega)))

private theorem twentyseven_large {p : ℕ} (hp : 1 < p) (r : p%3=1) :
    ∃ q, q.Prime ∧ 109 ≤ q ∧ q ≠ p ∧ q ∣ p^18+p^9+1 := by
  have v : p^9 ≡ 1 [MOD 3] := by simpa using (show p ≡ 1 [MOD 3] from r).pow 9
  obtain ⟨j,hj⟩ : ∃ j, p^9=3*j+1 := ⟨p^9/3,by change p^9%3=1%3 at v; omega⟩
  have jpos : 0 < j := by have := one_lt_pow₀ hp (show (9:ℕ) ≠ 0 by decide); omega
  have e : p^18+p^9+1 = 3*(3*j^2+3*j+1) := by
    rw [show p^18=(p^9)^2 by ring,hj]; ring
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show 3*j^2+3*j+1 ≠ 1 by omega)
  have dd : q ∣ p^18+p^9+1 := by rw [e]; exact d.trans (dvd_mul_left _ _)
  have ne : q ≠ 3 := by rintro rfl; omega
  refine ⟨q,hq,?_,?_,dd⟩
  · by_contra! lt
    have h := Nat.mod_modEq p q
    have m := (((h.pow 18).add (h.pow 9)).add_right 1).dvd_iff (dvd_refl _)
    exact residue_check ⟨q,lt⟩ ⟨p%q,(Nat.mod_lt _ hq.pos).trans lt⟩ hq ne (m.mpr dd)
  · rintro rfl
    have h : q ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have f := ((((h.pow 18).add (h.pow 9)).add_right 1).dvd_iff (dvd_refl _)).mp dd
    exact hq.ne_one (by simpa using f)

private theorem separate {p q : ℕ} (large : 109 ≤ q) (d : q ∣ p^6+p^3+1)
    (e : q ∣ p^18+p^9+1) : False := by
  have z := Nat.modEq_zero_iff_dvd.mpr d
  have u : p^9 ≡ 1 [MOD q] := by
    have eq : p^9 + (p^6+p^3+1) = p^3*(p^6+p^3+1)+1 := by ring
    have r := (z.mul_left (p^3)).add_right 1
    rw [← eq] at r
    simpa using ((z.add_left (p^9)).symm.trans r)
  rw [show p^18=(p^9)^2 by ring] at e
  have d3 := ((((u.pow 2).add u).add_right 1).dvd_iff (dvd_refl _)).mp e
  have := Nat.le_of_dvd (by decide) d3
  omega

private theorem prime_input {n k p : ℕ} (hk : Odd k) (ho : Odd n) (hs : σ 1 n = k*n)
    (hp : p ∈ n.primeFactors) :
    let a := σ 1 (p^n.factorization p)
    a ∣ k*n ∧ Odd (n.factorization p + 1) := by
  obtain ⟨pp,d,hn⟩ := Nat.mem_primeFactors.mp hp
  have prod := isMultiplicative_sigma.multiplicative_factorization (σ 1) hn
  rw [Nat.prod_factorization_eq_prod_primeFactors, hs] at prod
  have da : σ 1 (p^n.factorization p) ∣ k*n := by
    rw [prod]
    exact dvd_prod_of_mem (fun q => σ 1 (q^n.factorization q)) hp
  refine ⟨da,?_⟩
  have oddp : Odd p := by obtain ⟨u,hu⟩ := d; rw [hu] at ho; exact (Nat.odd_mul.mp ho).1
  have odda : Odd (σ 1 (p^n.factorization p)) := by
    have odd : Odd (k*n) := Nat.odd_mul.mpr ⟨hk,ho⟩
    obtain ⟨u,hu⟩ := da
    rw [hu] at odd
    exact (Nat.odd_mul.mp odd).1
  rwa [sigma_one_apply_prime_pow pp, Nat.odd_iff, geometric_parity oddp, ← Nat.odd_iff] at odda

private theorem account {n : ℕ} (hn : n ≠ 0) (hs : σ 1 n = 3*n) :
    (∑ p ∈ n.primeFactors, (σ 1 (p^n.factorization p)).factorization 3) =
      1 + n.factorization 3 := by
  have prod := isMultiplicative_sigma.multiplicative_factorization (σ 1) hn
  rw [Nat.prod_factorization_eq_prod_primeFactors,hs] at prod
  have nz : ∀ p ∈ n.primeFactors, σ 1 (p^n.factorization p) ≠ 0 :=
    prod_ne_zero_iff.mp (by rw [← prod]; positivity)
  have e := congrArg (fun m : ℕ => m.factorization 3) prod
  rw [Nat.factorization_prod nz,Finsupp.finsetSum_apply,Nat.factorization_mul (show (3:ℕ) ≠ 0 by decide) hn,
    Finsupp.add_apply,Nat.prime_three.factorization_self] at e
  exact e.symm

private theorem supplies {n p : ℕ} (ho : Odd n) (hs : σ 1 n = 3*n) (hp : p ∈ n.primeFactors) :
    let v := (σ 1 (p^n.factorization p)).factorization 3
    (1 ≤ v → p%3=1 ∧ ∀ q, q.Prime → 61 ≤ q → q ∣ p^2+p+1 → q ∈ n.primeFactors) ∧
    (2 ≤ v → p < 109 → (∃ q ∈ n.primeFactors, 109 ≤ q ∧ q ∣ p^6+p^3+1) ∧
      (p=7 → 1063 ∈ n.primeFactors)) ∧
    (3 ≤ v → ∃ q ∈ n.primeFactors, 109 ≤ q ∧ q ≠ p ∧ q ∣ p^18+p^9+1) := by
  obtain ⟨pp,_,hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨d,odd⟩ := prime_input (by decide) ho hs hp
  dsimp only
  rw [sigma_one_apply_prime_pow pp] at d ⊢
  let s := ∑ i ∈ range (n.factorization p + 1), p^i
  have nz : s ≠ 0 := by
    intro z
    change s ∣ 3*n at d
    rw [z,zero_dvd_iff] at d
    exact (by positivity : 3*n ≠ 0) d
  have lift (q) (hq : Nat.Prime q) (l : 61 ≤ q) (h : q ∣ s) : q ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp (h.trans d)).resolve_left ?_,hn⟩
    intro e
    have := Nat.le_of_dvd (show 0 < 3 by decide) e
    omega
  have f := forced pp.one_lt odd
  have first (h : 1 ≤ s.factorization 3) :=
    f.1 ((Nat.prime_three.dvd_iff_one_le_factorization nz).mpr h)
  refine ⟨fun h => ⟨(first h).1,fun q hq l e => lift q hq l (e.trans (first h).2)⟩,?_,?_⟩
  · intro hv small
    have e := f.2.1 ((Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) nz).mpr hv)
    obtain ⟨q,hq,l,b⟩ := ninth_large pp (first (by exact le_trans (by decide) hv)).1 small
    refine ⟨⟨q,lift q hq (by omega) (b.trans e),l,b⟩,?_⟩
    intro eq
    exact lift 1063 (by norm_num) (by decide) ((show 1063 ∣ p^6+p^3+1 by rw [eq]; decide).trans e)
  · intro hv
    have e := f.2.2 ((Nat.prime_three.pow_dvd_iff_le_factorization (k:=3) nz).mpr hv)
    obtain ⟨q,hq,l,ne,b⟩ := twentyseven_large pp.one_lt (first (by exact le_trans (by decide) hv)).1
    exact ⟨q,lift q hq (by omega) (b.trans e),l,ne,b⟩

private theorem suppliers_below {n p : ℕ} (ho : Odd n) (hs : σ 1 n = 3*n)
    (hp : p ∈ n.primeFactors) (small : p < 61) (v : 1 ≤ (σ 1 (p^n.factorization p)).factorization 3) :
    p = 7 ∨ (p = 13 ∧ 61 ∈ n.primeFactors) ∨ (p = 19 ∧ 127 ∈ n.primeFactors) ∨
      (p = 31 ∧ 331 ∈ n.primeFactors) ∨ (p = 37 ∧ 67 ∈ n.primeFactors) ∨
      (p = 43 ∧ 631 ∈ n.primeFactors) := by
  have enum : ∀ p : Fin 61, p.val.Prime → p.val%3=1 →
      p.val=7 ∨ p.val=13 ∨ p.val=19 ∨ p.val=31 ∨ p.val=37 ∨ p.val=43 := by decide +kernel
  obtain ⟨r,h⟩ := (supplies ho hs hp).1 v
  have cases : p=7 ∨ p=13 ∨ p=19 ∨ p=31 ∨ p=37 ∨ p=43 :=
    enum ⟨p,small⟩ (Nat.prime_of_mem_primeFactors hp) r
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · right; left; exact ⟨rfl,h 61 (by norm_num) (by decide) (by decide)⟩
  · right; right; left; exact ⟨rfl,h 127 (by norm_num) (by decide) (by decide)⟩
  · right; right; right; left; exact ⟨rfl,h 331 (by norm_num) (by decide) (by decide)⟩
  · right; right; right; right; left; exact ⟨rfl,h 67 (by norm_num) (by decide) (by decide)⟩
  · right; right; right; right; right; exact ⟨rfl,h 631 (by norm_num) (by decide) (by decide)⟩

private theorem one_count (S : Finset ℕ) (b : ℕ) :
    (∑ p ∈ S, if p=b then 1 else 0) ≤ 1 := by
  rw [sum_ite_eq']
  split <;> decide

/-- A prime q at least 109 must be the only prime at least 61.
Besides q itself, only 7 and at most one further contribution can occur.
For 7 that further contribution is possible only when q is 1063. -/
private theorem unique_large {n q : ℕ} (ho : Odd n) (hs : σ 1 n = 3*n)
    (hq : q ∈ n.primeFactors) (lq : 109 ≤ q)
    (uniq : ∀ p ∈ n.primeFactors, 61 ≤ p → p=q) :
    1+n.factorization 3 ≤ 4 := by
  let v (p : ℕ) := (σ 1 (p^n.factorization p)).factorization 3
  have cap (p) (hp : p ∈ n.primeFactors) : v p ≤ 2 := by
    by_contra! more
    have s := supplies ho hs hp
    obtain ⟨r,hr,lr,ne,d⟩ := s.2.2 more
    have er := uniq r hr (by omega)
    have lt : p < 109 := by
      by_contra! big
      exact ne (er.trans (uniq p hp (by omega)).symm)
    obtain ⟨t,ht,lt',e⟩ := (s.2.1 (le_trans (by decide) more) lt).1
    have et : t = r := (uniq t ht (by omega)).trans er.symm
    exact separate lr (et ▸ e) d
  let a := if q=127 then 19 else if q=331 then 31 else if q=631 then 43 else 7
  let T := n.primeFactors.erase q
  have bound (p) (h : p ∈ T) :
      v p ≤ (if p=7 then 1 else 0) + (if p=a then 1 else 0) := by
    obtain ⟨ne,hp⟩ := mem_erase.mp h
    have lt : p < 61 := lt_of_not_ge (fun ge => ne (uniq p hp ge))
    by_cases pos : 1 ≤ v p
    · have pair (h2 : 2 ≤ v p) : (p=7 → q=1063) ∧ q ∣ p^6+p^3+1 := by
        obtain ⟨⟨r,hr,lr,d⟩,seven⟩ := (supplies ho hs hp).2.1 h2 (by omega)
        exact ⟨fun e => (uniq _ (seven e) (by decide)).symm, (uniq r hr (by omega)) ▸ d⟩
      rcases suppliers_below ho hs hp lt pos with e|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
      · by_cases h2 : 2 ≤ v p
        · have eq := (pair h2).1 e
          have le := cap p hp
          simpa [a,eq,e] using le
        · split_ifs <;> omega
      · have := uniq 61 f (by decide); omega
      · have eq := (uniq 127 f (by decide)).symm
        have one : v p ≤ 1 := by
          by_contra! h2
          have d := (pair h2).2
          rw [e,eq] at d
          exact (by decide : ¬ 127 ∣ (19:ℕ)^6+19^3+1) d
        simpa [e,a,eq] using one
      · have eq := (uniq 331 f (by decide)).symm
        have one : v p ≤ 1 := by
          by_contra! h2
          have d := (pair h2).2
          rw [e,eq] at d
          exact (by decide : ¬ 331 ∣ (31:ℕ)^6+31^3+1) d
        simpa [e,a,eq] using one
      · have := uniq 67 f (by decide); omega
      · have eq := (uniq 631 f (by decide)).symm
        have one : v p ≤ 1 := by
          by_contra! h2
          have d := (pair h2).2
          rw [e,eq] at d
          exact (by decide : ¬ 631 ∣ (43:ℕ)^6+43^3+1) d
        simpa [e,a,eq] using one
    · omega
  have sum := sum_le_sum bound
  rw [sum_add_distrib] at sum
  have h₇ := one_count T 7
  have ha := one_count T a
  have b := cap q hq
  rw [← account (Nat.mem_primeFactors.mp hq).2.2 hs]
  change (∑ p ∈ n.primeFactors, v p) ≤ 4
  rw [← sum_erase_add _ v hq]
  change (∑ p ∈ T, v p) + v q ≤ 4
  omega

private theorem reach_sixty_one {n : ℕ} (ho : Odd n) (hs : σ 1 n = 3*n)
    (h3 : 3 ∈ n.primeFactors) : ∃ p ∈ n.primeFactors, 61 ≤ p := by
  by_contra! small
  let v (p : ℕ) := (σ 1 (p^n.factorization p)).factorization 3
  have bound (p) (hp : p ∈ n.primeFactors) : v p ≤ if p=7 then 1 else 0 := by
    have lt := small p hp
    have one : v p ≤ 1 := by
      by_contra! h
      obtain ⟨q,hq,lq,_⟩ := ((supplies ho hs hp).2.1 h (by omega)).1
      have := small q hq
      omega
    split
    · exact one
    · rename_i ne
      by_contra! pos
      rcases suppliers_below ho hs hp lt pos with e|⟨_,f⟩|⟨_,f⟩|⟨_,f⟩|⟨_,f⟩|⟨_,f⟩
      · exact ne e
      all_goals have := small _ f; omega
  have b := (sum_le_sum bound).trans (one_count _ _)
  obtain ⟨_,d,hn⟩ := Nat.mem_primeFactors.mp h3
  have pos := Nat.prime_three.factorization_pos_of_dvd hn d
  dsimp only [v] at b
  rw [account hn hs] at b
  omega

private theorem all_small {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (hs : σ 1 n = 3*n)
    (small : ∀ p ∈ n.primeFactors, p < 109)
    (few : (n.primeFactors.filter (37 ≤ ·)).card ≤ 2) :
    1+n.factorization 3 ≤ 4 := by
  let v (p : ℕ) := (σ 1 (p^n.factorization p)).factorization 3
  have bound (p) (hp : p ∈ n.primeFactors) :
      v p ≤ (if p=7 then 1 else 0) + (if p=13 then 1 else 0) + (if 37≤p then 1 else 0) := by
    have one : v p ≤ 1 := by
      by_contra! h
      obtain ⟨q,hq,lq,_⟩ := ((supplies ho hs hp).2.1 h (small p hp)).1
      exact (small q hq).not_ge lq
    by_cases lt : p < 37
    · by_cases pos : 1 ≤ v p
      · rcases suppliers_below ho hs hp (by omega) pos with e|⟨e,_⟩|⟨_,f⟩|⟨_,f⟩|⟨e,_⟩|⟨e,_⟩
        · simp [e] at one ⊢; exact one
        · simp [e] at one ⊢; exact one
        · have := small _ f; omega
        · have := small _ f; omega
        · omega
        · omega
      · omega
    · split_ifs <;> omega
  have b := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib] at b
  rw [card_filter] at few
  have h₇ := one_count n.primeFactors 7
  have h₁₃ := one_count n.primeFactors 13
  rw [← account hn hs]
  change (∑ p ∈ n.primeFactors, v p) ≤ 4
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L16-L19 (via LTS Wiki)
private theorem one_le_ratio {p : ℕ} (hp : 2 ≤ p) : 1 ≤ ((↑p : ℚ)/((↑p : ℚ)-1)) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L21-L22 (via LTS Wiki)
private theorem ratio_pos {p : ℕ} (hp : 2 ≤ p) : 0 < ((↑p : ℚ)/((↑p : ℚ)-1)) :=
  zero_lt_one.trans_le (one_le_ratio hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L24-L29 (via LTS Wiki)
private theorem ratio_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ((↑q : ℚ)/((↑q : ℚ)-1)) ≤ ((↑p : ℚ)/((↑p : ℚ)-1)) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hpq']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L31-L39 (via LTS Wiki)
private theorem prime_power_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((σ 1 (p ^ e) : ℕ) : ℚ) / (p : ℚ) ^ e ≤ ((↑p : ℚ)/((↑p : ℚ)-1)) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hgeom := geom_sum_mul_add ((p : ℚ) - 1) (e + 1)
  rw [sub_add_cancel, pow_succ] at hgeom
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  linarith only [hgeom]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L41-L60 (via LTS Wiki)
private theorem index_bound {n k : ℕ} (hn : n ≠ 0) (hs : σ 1 n = k * n) :
    (k : ℚ) ≤ ∏ p ∈ n.primeFactors, ((↑p : ℚ)/((↑p : ℚ)-1)) := by
  have hpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    (k : ℚ) = ((σ 1 n : ℕ) : ℚ) / (n : ℚ) := by
      rw [hs, Nat.cast_mul, mul_div_cancel_right₀ _ hpos.ne']
    _ = ∏ p ∈ n.primeFactors,
        ((σ 1 (p ^ n.factorization p) : ℕ) : ℚ) / (p : ℚ) ^ n.factorization p := by
      rw [Finset.prod_div_distrib]
      congr 1
      · rw [isMultiplicative_sigma.multiplicative_factorization _ hn,
          Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod]
      · have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
        simpa only [Nat.cast_prod, Nat.cast_pow] using h
    _ ≤ ∏ p ∈ n.primeFactors, ((↑p : ℚ)/((↑p : ℚ)-1)) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        exact prime_power_bound (Nat.prime_of_mem_primeFactors hp) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L65-L99 (via LTS Wiki)
private theorem prod_le_primesThrough {S : Finset ℕ} {lo hi : ℕ}
    (hlo : 2 ≤ lo) (hhi : 2 ≤ hi + 1)
    (hS : ∀ p ∈ S, lo ≤ p ∧ p.Prime)
    (hcard : S.card ≤ (((Finset.range (hi+1)).filter (fun p => lo ≤ p ∧ (if p ≤ 23 then p.Prime else p.Coprime (Nat.factorial 23))))).card) :
    (∏ p ∈ S, ((↑p : ℚ)/((↑p : ℚ)-1))) ≤ ∏ p ∈ ((Finset.range (hi+1)).filter (fun p => lo ≤ p ∧ (if p ≤ 23 then p.Prime else p.Coprime (Nat.factorial 23)))), ((↑p : ℚ)/((↑p : ℚ)-1)) := by
  let T := ((Finset.range (hi+1)).filter (fun p => lo ≤ p ∧ (if p ≤ 23 then p.Prime else p.Coprime (Nat.factorial 23))))
  let c := ((↑(hi+1 : ℕ) : ℚ)/((↑(hi+1 : ℕ) : ℚ)-1))
  have hlarge : ∀ p ∈ S \ T, ((↑p : ℚ)/((↑p : ℚ)-1)) ≤ c := by
    intro p hp
    obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hp
    have hgt : hi + 1 ≤ p := by
      by_contra! hlt
      have pr := (hS p hpS).2
      refine hpT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (hS p hpS).1, ?_⟩)
      split
      · exact pr
      · rw [pr.coprime_iff_not_dvd, pr.dvd_factorial]; assumption
    exact ratio_antitone hhi hgt
  have hsmall : ∀ p ∈ T \ S, c ≤ ((↑p : ℚ)/((↑p : ℚ)-1)) := by
    intro p hp
    have hpT := (Finset.mem_sdiff.mp hp).1
    obtain ⟨hlt, hpLo, _⟩ := Finset.mem_filter.mp hpT
    exact ratio_antitone (hlo.trans hpLo) (Finset.mem_range.mp hlt).le
  have hdiff : (S \ T).card ≤ (T \ S).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr hcard
  have hrest : (∏ p ∈ S \ T, ((↑p : ℚ)/((↑p : ℚ)-1))) ≤ ∏ p ∈ T \ S, ((↑p : ℚ)/((↑p : ℚ)-1)) := calc
    (∏ p ∈ S \ T, ((↑p : ℚ)/((↑p : ℚ)-1))) ≤ ∏ _p ∈ S \ T, c :=
      Finset.prod_le_prod
        (fun p hp => (ratio_pos (hlo.trans (hS p (Finset.mem_sdiff.mp hp).1).1)).le) hlarge
    _ ≤ ∏ _p ∈ T \ S, c := by
      simp only [Finset.prod_const]
      exact pow_le_pow_right₀ (one_le_ratio hhi) hdiff
    _ ≤ ∏ p ∈ T \ S, ((↑p : ℚ)/((↑p : ℚ)-1)) :=
      Finset.prod_le_prod (fun _ _ => (ratio_pos hhi).le) hsmall
  change (∏ p ∈ S, ((↑p : ℚ)/((↑p : ℚ)-1))) ≤ ∏ p ∈ T, ((↑p : ℚ)/((↑p : ℚ)-1))
  rw [← Finset.prod_inter_mul_prod_sdiff S T, ← Finset.prod_inter_mul_prod_sdiff T S,
    Finset.inter_comm T S]
  refine mul_le_mul_of_nonneg_left hrest (Finset.prod_nonneg fun p hp => ?_)
  exact (ratio_pos (hlo.trans (hS p (Finset.mem_inter.mp hp).1).1)).le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L101-L112 (via LTS Wiki)
private theorem card_bound {n k lo hi r : ℕ} {a : ℚ}
    (hn : n ≠ 0) (hs : σ 1 n = k * n)
    (hlo : 2 ≤ lo) (hhi : 2 ≤ hi + 1)
    (hprimes : ∀ p ∈ n.primeFactors, lo ≤ p)
    (hcard : (((Finset.range (hi+1)).filter (fun p => lo ≤ p ∧ (if p ≤ 23 then p.Prime else p.Coprime (Nat.factorial 23))))).card = r)
    (hprod : (∏ p ∈ ((Finset.range (hi+1)).filter (fun p => lo ≤ p ∧ (if p ≤ 23 then p.Prime else p.Coprime (Nat.factorial 23)))), ((↑p : ℚ)/((↑p : ℚ)-1))) < a)
    (ha : a ≤ (k : ℚ)) : r + 1 ≤ n.primeFactors.card := by
  by_contra! h
  have hle := prod_le_primesThrough hlo hhi
    (fun p hp => ⟨hprimes p hp, Nat.prime_of_mem_primeFactors hp⟩)
    (by rw [hcard]; omega)
  exact (not_lt_of_ge ha) ((index_bound hn hs).trans_lt (hle.trans_lt hprod))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L114-L119 (via LTS Wiki)
private theorem prime_ge_three {n p : ℕ} (hodd : Odd n) (hp : p ∈ n.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨x,hx⟩ := hd
  rw [hx] at hodd
  have hoddp := (Nat.odd_mul.mp hodd).1
  rw [Nat.odd_iff] at hoddp
  omega

/-- If the factor at three stops at the second power the Euler product
overestimates that factor by the ratio 27/26. -/
private theorem short_three {n : ℕ} (hn : n ≠ 0) (hs : σ 1 n = 3*n)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3=2) :
    (3 : ℚ) ≤ (26/27) * ∏ p ∈ n.primeFactors, (p:ℚ)/((p:ℚ)-1) := by
  let f (p : ℕ) := ((σ 1 (p^n.factorization p) : ℕ) : ℚ) / (p:ℚ)^n.factorization p
  let R (p : ℕ) := (p:ℚ)/((p:ℚ)-1)
  have prod : (3:ℚ) = ∏ p ∈ n.primeFactors, f p := by
    have hp : (0:ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    dsimp only [f]
    rw [prod_div_distrib,← Nat.cast_prod]
    have h := isMultiplicative_sigma.multiplicative_factorization (σ 1) hn
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    rw [← h,hs,Nat.cast_mul]
    have h' := congrArg (fun x : ℕ => (x : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
    rw [Nat.cast_prod] at h'
    simp only [Nat.cast_pow] at h'
    rw [← h',mul_div_cancel_right₀ _ hp.ne']
    norm_num
  have e : f 3 = (26/27)*R 3 := by
    dsimp only [f,R]
    rw [he,sigma_one_apply_prime_pow Nat.prime_three]
    norm_num [sum_range_succ]
  have le : (∏ p ∈ n.primeFactors.erase 3, f p) ≤ ∏ p ∈ n.primeFactors.erase 3, R p :=
    prod_le_prod (fun p _ => by dsimp only [f]; positivity)
      (fun p h => prime_power_bound (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2) _)
  change (3:ℚ) ≤ (26/27)*∏ p ∈ n.primeFactors, R p
  rw [prod,← mul_prod_erase _ f h3,← mul_prod_erase _ R h3,e,← mul_assoc]
  exact mul_le_mul_of_nonneg_left le (by dsimp [R]; norm_num)

private theorem fewer_products {n : ℕ} (ho : Odd n) (S : Finset ℕ) (sub : S ⊆ n.primeFactors)
    (r hi : ℕ) (hhi : 2 ≤ hi+1) (hc : S.card ≤ r)
    (card : ((range (hi+1)).filter (fun p => 3 ≤ p ∧ (if p ≤ 23 then p.Prime else p.Coprime (Nat.factorial 23)))).card = r) :
    (∏ p ∈ S, (p:ℚ)/((p:ℚ)-1)) ≤
    ∏ p ∈ (range (hi+1)).filter (fun p => 3 ≤ p ∧ (if p ≤ 23 then p.Prime else p.Coprime (Nat.factorial 23))), (p:ℚ)/((p:ℚ)-1) :=
  prod_le_primesThrough (by decide) hhi
    (fun _ h => ⟨prime_ge_three ho (sub h),Nat.prime_of_mem_primeFactors (sub h)⟩)
    (hc.trans_eq card.symm)

/- Euler-product ceilings with one, two or three specified large primes. -/
set_option maxHeartbeats 1200000 in
private theorem caps {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (hs : σ 1 n = 3*n)
    (h3 : 3 ∈ n.primeFactors) (size : n.primeFactors.card ≤ 9) :
    (∀ q ∈ n.primeFactors, 109 ≤ q → ∀ p ∈ n.primeFactors, 61 ≤ p → p=q) ∧
    (∀ q ∈ n.primeFactors, 61 ≤ q → n.factorization 3 ≠ 2 ∧
      (n.primeFactors.filter (37 ≤ ·)).card ≤ 2) := by
  let S := n.primeFactors
  let R (p : ℕ) := (p:ℚ)/((p:ℚ)-1)
  have low : (3:ℚ) ≤ ∏ x ∈ S, R x := by simpa [S,R] using index_bound hn hs
  have step (p : ℕ) {l : ℕ} (hl : 2 ≤ l) (hp : l ≤ p) (T : Finset ℕ) (sub : T ⊆ S)
      {v : ℚ} (b : (∏ x ∈ T, R x) ≤ v) : R p * (∏ x ∈ T, R x) ≤ R l * v :=
    mul_le_mul (ratio_antitone hl hp) b
      (prod_nonneg fun x h => (ratio_pos (Nat.prime_of_mem_primeFactors (sub h)).two_le).le)
      (ratio_pos hl).le
  have sq : S.card ≤ 9 := size
  constructor
  · intro q hq lq p hp lp
    by_contra nqp
    have h : p ∈ S.erase q := mem_erase.mpr ⟨nqp,hp⟩
    have sub : (S.erase q).erase p ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have b := fewer_products ho _ sub 7 19 (by decide) (by
      rw [card_erase_of_mem h,card_erase_of_mem hq]; omega) (by decide)
    have b' := step p (l:=61) (by decide) lp _ sub b
    rw [mul_prod_erase _ R h] at b'
    have b'' := step q (l:=109) (by decide) lq _ (erase_subset _ _) b'
    rw [mul_prod_erase _ R hq] at b''
    exact (not_lt_of_ge (low.trans b'')) (by dsimp [R]; decide +kernel)
  · intro q hq lq
    constructor
    · intro he
      have sub : S.erase q ⊆ S := erase_subset _ _
      have b := fewer_products ho _ sub 8 23 (by decide) (by
        rw [card_erase_of_mem hq]; omega) (by decide)
      have b' := step q (l:=61) (by decide) lq _ sub b
      rw [mul_prod_erase _ R hq] at b'
      have c := (short_three hn hs h3 he).trans (mul_le_mul_of_nonneg_left b' (by norm_num))
      exact (not_lt_of_ge c) (by dsimp [R]; decide +kernel)
    · by_contra! more
      have mq : q ∈ S.filter (37 ≤ ·) := mem_filter.mpr ⟨hq,by omega⟩
      have two : 1 < ((S.filter (37 ≤ ·)).erase q).card := by
        rw [card_erase_of_mem mq]; exact Nat.lt_sub_of_add_lt more
      obtain ⟨p,hp,u,hu,ne⟩ := one_lt_card.mp two
      obtain ⟨pq,hp⟩ := mem_erase.mp hp
      obtain ⟨uq,hu⟩ := mem_erase.mp hu
      obtain ⟨hp,lp⟩ := mem_filter.mp hp
      obtain ⟨hu,lu⟩ := mem_filter.mp hu
      have mp : p ∈ S.erase q := mem_erase.mpr ⟨pq,hp⟩
      have mu : u ∈ (S.erase q).erase p := mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨uq,hu⟩⟩
      have s₂ : (S.erase q).erase p ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have s₃ : ((S.erase q).erase p).erase u ⊆ S := (erase_subset _ _).trans s₂
      have b := fewer_products ho _ s₃ 6 17 (by decide) (by
        rw [card_erase_of_mem mu,card_erase_of_mem mp,card_erase_of_mem hq]; omega) (by decide)
      have b' := step u (l:=37) (by decide) lu _ s₃ b
      rw [mul_prod_erase _ R mu] at b'
      have b'' := step p (l:=37) (by decide) lp _ s₂ b'
      rw [mul_prod_erase _ R mp] at b''
      have b''' := step q (l:=61) (by decide) lq _ (erase_subset _ _) b''
      rw [mul_prod_erase _ R hq] at b'''
      exact (not_lt_of_ge (low.trans b''')) (by dsimp [R]; decide +kernel)

/-- An odd triperfect number divisible by three cannot have just nine
distinct prime factors. -/
theorem triperfect_ten {n : ℕ} (ho : Odd n) (hs : σ 1 n = 3*n) (h3 : 3 ∈ n.primeFactors) :
    10 ≤ n.primeFactors.card := by
  by_contra! lt
  obtain ⟨_,d,hn⟩ := Nat.mem_primeFactors.mp h3
  obtain ⟨q,hq,lq⟩ := reach_sixty_one ho hs h3
  obtain ⟨unique,limit⟩ := caps ho hn hs h3 (by omega)
  obtain ⟨ne,few⟩ := limit q hq lq
  have up : 1+n.factorization 3 ≤ 4 := by
    by_cases large : ∃ p ∈ n.primeFactors, 109 ≤ p
    · obtain ⟨p,hp,lp⟩ := large
      exact unique_large ho hs hp lp (unique p hp lp)
    · push Not at large
      exact all_small ho hn hs large few
  have odd := Nat.odd_iff.mp (prime_input (by decide) ho hs h3).2
  have pos := Nat.prime_three.factorization_pos_of_dvd hn d
  omega

private theorem low_five {n : ℕ} (ho : Odd n) (d : ¬ 3 ∣ n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have ge := prime_ge_three ho hp
  have ne : p ≠ 3 := by rintro rfl; exact d (Nat.dvd_of_mem_primeFactors hp)
  have prime := Nat.prime_of_mem_primeFactors hp
  by_contra! lt
  have e : p=4 := by omega
  exact (by decide : ¬ Nat.Prime 4) (e ▸ prime)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem large_support {n k : ℕ} (ho : Odd n) (hn : n ≠ 0)
    (hs : σ 1 n = k*n) (hk : 6 ≤ k) : 141 ≤ n.primeFactors.card :=
  card_bound (lo:=3) (hi:=811) (r:=140) (a:=6) hn hs (by decide) (by decide)
    (fun _ h => prime_ge_three ho h) (by decide +kernel) (by decide +kernel) (by exact_mod_cast hk)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem skip_three {n k : ℕ} (ho : Odd n) (hn : n ≠ 0)
    (hs : σ 1 n = k*n) (hk : 4 ≤ k) : 3 ∣ n ∨ 140 ≤ n.primeFactors.card := by
  by_cases d : 3 ∣ n
  · exact Or.inl d
  exact Or.inr (card_bound (lo:=5) (hi:=811) (r:=139) (a:=4) hn hs (by decide) (by decide)
    (low_five ho d) (by decide +kernel) (by decide +kernel) (by exact_mod_cast hk))


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.lean#L162-L177 (via LTS Wiki)
theorem square_of_even_exponents {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, Even (n.factorization p)) :
    ∃ m : ℕ, n = m ^ 2 := by
  let m := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  refine ⟨m, ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul]
      have hEven := Nat.even_iff.mp (h p hp)
      congr 1
      omega
    _ = m ^ 2 := Finset.prod_pow _ _ _

private theorem square_of_odd_index {n k : ℕ} (ho : Odd n) (hn : n ≠ 0)
    (hk : Odd k) (hs : σ 1 n = k*n) : ∃ m : ℕ, n = m^2 := by
  apply square_of_even_exponents hn
  intro p hp
  have e := Nat.odd_iff.mp (prime_input hk ho hs hp).2
  rw [Nat.even_iff]; omega

/-- The triperfect square case, with additional information according to
whether three divides n. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → (∃ m : ℕ, n = m^2) → 10 ≤ n.primeFactors.card →
    (3 ∣ n → ∃ q ∈ n.primeFactors, 61 ≤ q) →
    (¬ 3 ∣ n → 33 ≤ n.primeFactors.card) → σ 1 n ≠ 3*n

/-- Index four needs at least 21 primes, or at least 140 without three. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 21 ≤ n.primeFactors.card → (3 ∣ n ∨ 140 ≤ n.primeFactors.card) →
    σ 1 n ≠ 4*n

/-- Index five needs a square and at least 54 primes. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → (∃ m : ℕ, n = m^2) → 54 ≤ n.primeFactors.card →
    (3 ∣ n ∨ 140 ≤ n.primeFactors.card) → σ 1 n ≠ 5*n

/-- All larger indices require at least 141 distinct primes. -/
def H4 : Prop :=
  ∀ n k : ℕ, Odd n → 6 ≤ k → 141 ≤ n.primeFactors.card → σ 1 n ≠ k*n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA17666_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n k hn ho hk _ hs
  have nz : n ≠ 0 := by omega
  rcases (show k=3 ∨ k=4 ∨ k=5 ∨ 6≤k by omega) with rfl|rfl|rfl|big
  · have skip (d : ¬ 3 ∣ n) : 33 ≤ n.primeFactors.card :=
      card_bound (lo:=5) (hi:=139) (r:=32) (a:=3) nz hs (by decide) (by decide)
        (low_five ho d) (by decide +kernel) (by decide +kernel) (by norm_num)
    have mem (d : 3 ∣ n) : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,nz⟩
    have ten : 10 ≤ n.primeFactors.card := by
      by_cases d : 3 ∣ n
      · exact triperfect_ten ho hs (mem d)
      · exact le_trans (by decide) (skip d)
    exact h1 n ho (square_of_odd_index ho nz (by decide) hs) ten
      (fun d => reach_sixty_one ho hs (mem d)) skip hs
  · have large : 21 ≤ n.primeFactors.card :=
      card_bound (lo:=3) (hi:=73) (r:=20) (a:=4) nz hs (by decide) (by decide)
        (fun _ h => prime_ge_three ho h) (by decide +kernel) (by decide +kernel) (by norm_num)
    exact h2 n ho large (skip_three ho nz hs (by decide)) hs
  · have large : 54 ≤ n.primeFactors.card :=
      card_bound (lo:=3) (hi:=251) (r:=53) (a:=5) nz hs (by decide) (by decide)
        (fun _ h => prime_ge_three ho h) (by decide +kernel) (by decide +kernel) (by norm_num)
    exact h3 n ho (square_of_odd_index ho nz (by decide) hs) large (skip_three ho nz hs (by decide)) hs
  · exact h4 n k ho big (large_support ho nz hs big) hs

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R2
