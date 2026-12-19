import OMAReductions.R_arxiv_1804_06328_R1

-- Reduction arxiv-1804.06328.R1.H2.R2 of step arxiv-1804.06328.R1.H2
-- Credit: @GTXFerrari

/-!
# Prime-power obstruction and multiplicities in cyclic quotients

Li, Pott and Schüler, arXiv:1804.06328, Proposition 5.10 and Corollary 5.11
give exponent restrictions and classify prime-size primitive formal dual
sets. Here we count projected differences with multiplicity and give a
direct cyclic obstruction in the equality case via the sum of the lifts
of the residue 1.

For the prime-power classification see R. D. Malikiosis, arXiv:1704.04183,
Theorem 6.1, and for two primes compare Lemma 7.1 and Proposition 7.2.
Here the prime-power argument uses total ramification in the cyclotomic
ring of integers and reduction of a mask in the cyclic group algebra.
The two-prime bounds come from counting equal residues in projections.

The remaining cases are two primes with both dividing both sizes, and
three or more primes with restrictions on every one- or two-prime quotient.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R2
open Finset


/-- A set of p points covering every invertible difference modulo p²
is a transversal modulo p. Each lift of 1 occurs between two such
representatives. Summing these differences forces p to divide 2. -/
lemma transversal {α : Type} {p : ℕ} (hp : p.Prime) (S : Finset α) (size : S.card = p)
    (f : α → ZMod (p^2))
    (covers : ∀ u : (ZMod (p^2))ˣ, ∃ x ∈ S, ∃ y ∈ S, f x - f y = ↑u) :
    p = 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p^2) := ⟨one_lt_pow₀ hp.one_lt (by decide)⟩
  have nz : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x₀,_⟩ := card_pos.mp (show 0 < S.card by rw [size]; exact hp.pos)
  have : Nonempty α := ⟨x₀⟩
  let U := univ.image (fun u : (ZMod (p^2))ˣ => (u : ZMod (p^2)))
  let g := fun a : α × α => f a.1 - f a.2
  have fill : U = S.offDiag.image g := by
    have sub : U ⊆ S.offDiag.image g := by
      intro z hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,y,hy,e⟩ := covers u
      have xy : x ≠ y := by
        intro eq
        subst y
        exact u.ne_zero (by rw [← e,sub_self])
      exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,xy⟩,e⟩
    apply eq_of_subset_of_card_le sub
    apply card_image_le.trans
    have val : Function.Injective (fun u : (ZMod (p^2))ˣ => (u : ZMod (p^2))) :=
      fun _ _ h => Units.ext h
    unfold U
    rw [offDiag_card,size,card_image_of_injective _ val,card_univ,
      ZMod.card_units_eq_totient,Nat.totient_prime_pow hp (by decide)]
    simp [Nat.mul_sub]
  let r := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have inj (x y : α) (hx : x ∈ S) (hy : y ∈ S) (eq : r (f x) = r (f y)) : x = y := by
    by_contra h
    have hu : f x - f y ∈ U := by
      rw [fill]
      exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,h⟩,rfl⟩
    obtain ⟨u,_,eu⟩ := mem_image.mp hu
    exact (u.isUnit.map r).ne_zero (by rw [eu,map_sub,eq,sub_self])
  let lift := fun j : ℕ => ((1 + p*j : ℕ) : ZMod (p^2))
  have unit (j : ℕ) : IsUnit (lift j) := by
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      (((Nat.coprime_add_mul_left_left 1 p j).mpr (Nat.coprime_one_left _)).pow_right 2)
  have diff (j : ℕ) : ∃ x ∈ S, ∃ y ∈ S, f x - f y = lift j := covers (unit j).unit
  choose a ha b hb ab using diff
  have one (j : ℕ) : r (f (a j)) - r (f (b j)) = 1 := by
    rw [← map_sub,ab]
    simp [lift]
  have lim (j : ℕ) (h : j ∈ range p) : 1+p*j < p^2 := by
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (mem_range.mp h))
    rw [Nat.mul_succ] at this
    rw [sq]
    have := hp.two_le
    omega
  have unique (i j : ℕ) (hi : i ∈ range p) (hj : j ∈ range p)
      (ea : a i = a j) (eb : b i = b j) : i = j := by
    have eq : lift i = lift j := by rw [← ab,← ab,ea,eb]
    have v := congrArg ZMod.val eq
    unfold lift at v
    rw [ZMod.val_natCast_of_lt (lim i hi), ZMod.val_natCast_of_lt (lim j hj)] at v
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel v)
  have sum (c : ℕ → α) (hc : ∀ j, c j ∈ S) (hi : Set.InjOn c (range p)) :
      (∑ j ∈ range p, f (c j)) = ∑ x ∈ S, f x := by
    have eq : (range p).image c = S := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x _ => hc x) ?_
      rw [card_image_of_injOn hi,card_range,size]
    rw [← sum_image hi,eq]
  have ai : Set.InjOn a (range p) := by
    intro i hi j hj e
    apply unique i j hi hj e
    apply inj _ _ (hb i) (hb j)
    have h := (one i).trans (one j).symm
    rw [e] at h
    exact sub_right_inj.mp h
  have bi : Set.InjOn b (range p) := by
    intro i hi j hj e
    refine unique i j hi hj ?_ e
    apply inj _ _ (ha i) (ha j)
    have h := (one i).trans (one j).symm
    rw [e] at h
    exact sub_left_inj.mp h
  have zero : ((p*(1+∑ j ∈ range p, j) : ℕ) : ZMod (p^2)) = 0 := by
    calc
      _ = ∑ j ∈ range p, lift j := by
        simp only [lift,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sum,
          sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum]
        ring
      _ = 0 := by simp_rw [← ab]; rw [sum_sub_distrib,sum a ha ai,sum b hb bi,sub_self]
  have dvd := (ZMod.natCast_eq_zero_iff _ _).mp zero
  rw [sq] at dvd
  have first := Nat.dvd_of_mul_dvd_mul_left hp.pos dvd
  have twice := dvd_mul_of_dvd_left first 2
  rw [add_mul,one_mul,sum_range_id_mul_two] at twice
  have dp : p ∣ 2 := (Nat.dvd_add_left (dvd_mul_right p (p-1))).mp twice
  exact le_antisymm (Nat.le_of_dvd (by decide) dp) hp.two_le

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

-- The following character lemmas are adapted from @dzako's PR 294428. Both
-- proofs are included here and use only the merged parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8487aff3845fe4b241e02de3c517e19e08701a/proofs/arxiv-1804.06328.R1.H2.R1.H1.lean
private lemma strict {N : ℕ} [NeZero N] {T : Finset (ZMod N)}
    (ht : IsPrimitive T) (y : ZMod N) (hy : y ≠ 0) : nu T y < T.card := by
  by_contra! h
  have move (t : ZMod N) (e : t ∈ T) : t+y ∈ T := by
    by_contra fail
    have le : nu T y ≤ (T.erase t).card := by
      unfold nu
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hp',v⟩ := Finset.mem_filter.mp hp
        obtain ⟨a,b⟩ := Finset.mem_product.mp hp'
        refine Finset.mem_erase.mpr ⟨?_,b⟩
        intro eq
        apply fail
        rw [← eq,v,add_comm,sub_add_cancel]
        exact a
      · intro p hp q hq eq
        have v := (Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2
        rw [eq] at v
        exact Prod.ext (sub_left_inj.mp v) eq
    exact (Finset.card_erase_lt_of_mem e).not_ge (h.trans le)
  apply ht.2 (AddSubgroup.zmultiples y) (AddSubgroup.zmultiples_ne_bot.mpr hy)
  intro t et x ex
  obtain ⟨i,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ex
  have multiple (n : ℕ) : t+n • y ∈ T := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul,← add_assoc]
      exact move _ ih
  simpa only [nsmul_eq_mul,ZMod.natCast_zmod_val,zsmul_eq_mul] using multiple (i : ZMod N).val

private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ)*x=(a : ℂ)) : b ∣ a := by
  let q : ℚ := (a:ℚ)/b
  have ne : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q=x := by
    simp only [q,map_div₀,map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm,h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R:=ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b:ℚ) * (z:ℚ) = (a:ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast e.symm⟩

lemma integral_bound : ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive T →
    ∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card) := by
  intro N _ S T dual ht y
  refine ⟨?_,strict ht y⟩
  apply integer_test dual.2.1.card_pos (((‖∑ s ∈ S, chi N y s‖ : ℝ) : ℂ)^2)
  · rw [norm_sq_sum_chi_eq]
    refine IsIntegral.sum _ (fun x _ => IsIntegral.mul (isIntegral_natCast _) ?_)
    apply IsIntegral.of_pow (NeZero.pos N)
    rw [← chi_nsmul_right,nsmul_eq_mul,ZMod.natCast_self,zero_mul,chi_zero_right]
    exact isIntegral_one
  · exact_mod_cast dual.2.2 y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8487aff3845fe4b241e02de3c517e19e08701a/proofs/arxiv-1804.06328.R1.H2.R1.H2.lean
open Polynomial in
private lemma transfer {N : ℕ} [NeZero N] {z : ℂ} (h : IsPrimitiveRoot z N)
    (u : (ZMod N)ˣ) (f : ℤ[X]) (hf : aeval z f = 0) :
    aeval (z ^ (u : ZMod N).val) f = 0 := by
  have pos := NeZero.pos N
  have same := h.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (h.isIntegral pos) hf)
  rw [← cyclotomic_eq_minpoly h pos,cyclotomic_eq_minpoly same pos]
  exact minpoly.aeval _ _

open Polynomial in
lemma unit_invariance : ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T →
    ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y := by
  intro N _ S T dual u y
  let z := Complex.exp (2*Real.pi*Complex.I/(N:ℂ))
  let p : ℤ[X] := (T.card : ℤ[X]) *
    (∑ x : ZMod N, (nu S x : ℤ[X]) * X^(x.val*y.val)) - (S.card:ℤ[X])^2 * nu T y
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have he (x : ZMod N) : z^(x.val*y.val) = chi N y x := by
    unfold z chi
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have eval (w : ℂ) (v : ZMod N)
      (hw : ∀ x : ZMod N, w^(x.val*y.val) = chi N v x) :
      aeval w p = (S.card:ℂ)^2 * nu T v - (S.card:ℂ)^2 * nu T y := by
    dsimp only [p]
    simp only [map_sub,map_mul,map_natCast,map_sum,map_pow,aeval_X,hw]
    rw [← norm_sq_sum_chi_eq]
    congr 1
    exact_mod_cast dual.2.2 v
  have vanish : aeval z p = 0 := by rw [eval z y he,sub_self]
  have vanish' := transfer hz u p vanish
  have hw (x : ZMod N) :
      (z^(u : ZMod N).val)^(x.val*y.val) = chi N (↑u*y) x := by
    rw [← pow_mul,mul_comm (u : ZMod N).val,pow_mul,he,← chi_nsmul_left,
        nsmul_eq_mul,ZMod.natCast_zmod_val]
  rw [eval _ _ hw,sub_eq_zero] at vanish'
  have nz : (S.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr dual.1.card_pos.ne'
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 nz) vanish'

section PrimePowers
open Polynomial NumberField

open AddMonoidAlgebra in
/-- A shift fixing the mask in the group algebra over a field fixes the set. -/
lemma shift_zero {N p : ℕ} [Fact p.Prime] {S : Finset (ZMod N)}
    (s : IsPrimitive S) (d : ZMod N)
    (shift : (∑ x ∈ S, single x (1 : ZMod p)) * single d 1 =
      ∑ x ∈ S, single x (1 : ZMod p)) : d = 0 := by
  let A := ∑ x ∈ S, single x (1 : ZMod p)
  let H : AddSubgroup (ZMod N) := {
    carrier := {h | A * single h 1 = A}
    zero_mem' := by change A * single 0 1 = A; rw [← one_def,mul_one]
    add_mem' := by
      intro a b ha hb
      change A * single a 1 = A at ha
      change A * single b 1 = A at hb
      change A * single (a+b) 1 = A
      simpa only [mul_assoc,single_mul_single,one_mul] using
        (congrArg (fun z => z * single b 1) ha).trans hb
    neg_mem' := by
      intro a ha
      change A * single a 1 = A at ha
      change A * single (-a) 1 = A
      rw [← ha,mul_assoc,single_mul_single,add_neg_cancel,one_mul,← one_def,mul_one,ha]
  }
  by_contra hd
  have ne : H ≠ ⊥ := fun e => hd (AddSubgroup.mem_bot.mp (e ▸ (show d ∈ H from shift)))
  apply s.2 H ne
  intro x hx h hh
  change A * single h 1 = A at hh
  have eq := congrArg (fun v : AddMonoidAlgebra (ZMod p) (ZMod N) => v.coeff (x+h)) hh
  dsimp only [A] at eq
  rw [sum_mul] at eq
  simp only [single_mul_single,one_mul,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,add_left_inj] at eq
  by_contra hn
  simp [hx,hn] at eq

/-- In a totally ramified ring a product divisible by the square of
the rational prime has a factor divisible by that prime. -/
lemma ramified_split {R : Type} [CommRing R] [IsDomain R] {π a b t : R}
    (prime : Prime π) (n : ℕ) (assoc : Associated t (π ^ n))
    (div : t ^ 2 ∣ a*b) : t ∣ a ∨ t ∣ b := by
  rw [assoc.dvd_iff_dvd_left,assoc.dvd_iff_dvd_left]
  rw [(assoc.pow_pow (n := 2)).dvd_iff_dvd_left,← pow_mul,pow_dvd_iff_le_emultiplicity,
    emultiplicity_mul prime,mul_two,Nat.cast_add] at div
  rw [pow_dvd_iff_le_emultiplicity,pow_dvd_iff_le_emultiplicity]
  by_contra! h
  exact (ENat.add_lt_add h.1 h.2).not_ge div

open AddMonoidAlgebra in
/-- Divisibility of a prime-power character sum by p would force a
period of order p. Evaluate the mask in the cyclic group algebra mod p. -/
lemma mask_obstruction {p k : ℕ} [hp : Fact p.Prime] {S : Finset (ZMod (p^(k+1)))}
    (s : IsPrimitive S) (q : ℤ[X])
    (dv : cyclotomic (p^(k+1)) ℤ ∣ (∑ x ∈ S, X^x.val : ℤ[X]) - p*q) : False := by
  let F : ℤ[X] := ∑ x ∈ S, X^x.val
  let a := single (1 : ZMod (p^(k+1))) (1 : ZMod p)
  have ap (n : ℕ) : a^n = single (n : ZMod (p^(k+1))) (1 : ZMod p) := by
    simp [a,single_pow,nsmul_eq_mul]
  have h : (X^(p^(k+1)) - 1 : ℤ[X]) ∣ (F-(p : ℤ[X])*q)*(X^(p^k)-1) := by
    rw [← cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p k]
    exact mul_dvd_mul dv dvd_rfl
  have zero : aeval a ((F-(p : ℤ[X])*q)*(X^(p^k)-1)) = 0 := by
    apply aeval_eq_zero_of_dvd_aeval_eq_zero h
    rw [map_sub,map_pow,aeval_X,ap,map_one,ZMod.natCast_self,← one_def,sub_self]
  have z : (p : AddMonoidAlgebra (ZMod p) (ZMod (p^(k+1)))) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod (p^(k+1))))),
      ZMod.natCast_self,map_zero]
  have val : aeval a F = ∑ x ∈ S, single x (1 : ZMod p) := by
    simp only [F,map_sum,map_pow,aeval_X,ap,ZMod.natCast_zmod_val]
  rw [map_mul,map_sub,val,map_mul,map_natCast,z,zero_mul,sub_zero,
    map_sub,map_one,map_pow,aeval_X,ap,mul_sub,mul_one,sub_eq_zero] at zero
  have shift := shift_zero s _ zero
  have lt : p^k < p^(k+1) := pow_lt_pow_right₀ hp.out.one_lt (by omega)
  exact lt.not_ge (Nat.le_of_dvd (pow_pos hp.out.pos _) ((ZMod.natCast_eq_zero_iff _ _).mp shift))

lemma sum_not_divisible {p k : ℕ} [Fact p.Prime] {S : Finset (ZMod (p^(k+1)))}
    (s : IsPrimitive S) {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)} ℚ K] {ζ : K} (hz : IsPrimitiveRoot ζ (p^(k+1))) :
    ¬ (p : 𝓞 K) ∣ ∑ x ∈ S, hz.toInteger ^ x.val := by
  rintro ⟨b,hb⟩
  obtain ⟨q,hq⟩ := hz.integralPowerBasisOfPrimePow.exists_eq_aeval' b
  rw [hz.integralPowerBasisOfPrimePow_gen] at hq
  apply mask_obstruction s q
  rw [cyclotomic_eq_minpoly hz (NeZero.pos _)]
  apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral (NeZero.pos _))
  have h : aeval hz.toInteger ((∑ x ∈ S, X^x.val : ℤ[X]) - (p : ℤ[X])*q) = 0 := by
    rw [map_sub,map_mul,map_natCast,← hq,← hb]
    simp only [map_sum,map_pow,aeval_X,sub_self]
  let i := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  change aeval (i hz.toInteger) _ = 0
  rw [aeval_algHom_apply,h,map_zero]

/-- Transfer the value of the squared character norm to any characteristic
zero field containing a primitive root of the same order. -/
lemma norm_transport {N : ℕ} [NeZero N] (hn : 1 < N) (S : Finset (ZMod N)) (m : ℕ)
    (value : ‖∑ x ∈ S, chi N 1 x‖^2 = (m : ℝ))
    {K : Type} [Field K] [CharZero K] {ζ : K} (hz : IsPrimitiveRoot ζ N) :
    (∑ x ∈ S, ζ ^ x.val) * (∑ x ∈ S, ζ⁻¹ ^ x.val) = (m : K) := by
  let P : ℤ[X] := (∑ x ∈ S, X^x.val) * (∑ x ∈ S, X^(N-x.val)) - (m : ℤ[X])
  have eval {L : Type} [Field L] [CharZero L] {w : L} (hw : IsPrimitiveRoot w N) :
      aeval w P = (∑ x ∈ S, w ^ x.val) * (∑ x ∈ S, w⁻¹ ^ x.val) - (m : L) := by
    have eq (x : ZMod N) : w^(N-x.val) = w⁻¹ ^ x.val := by
      rw [pow_sub₀ _ (hw.ne_zero (NeZero.ne N)) (ZMod.val_lt x).le,hw.pow_eq_one,
        one_mul,inv_pow]
    simp only [P,map_sub,map_mul,map_sum,map_pow,aeval_X,map_natCast,eq]
  let z := Complex.exp (2*Real.pi*Complex.I/(N:ℂ))
  have h : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have eq (x : ZMod N) : z^x.val = chi N 1 x := by
    have : Fact (1 < N) := ⟨hn⟩
    unfold z chi
    rw [← Complex.exp_nat_mul,ZMod.val_one,mul_one]
    congr 1
    ring
  have conj : z⁻¹ = starRingEnd ℂ z := by
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm'_eq_one (NeZero.ne N),one_pow,
      Complex.ofReal_one]
  have zero : aeval z P = 0 := by
    rw [eval h,conj]
    simp_rw [← map_pow,← map_sum,eq]
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,value,Complex.ofReal_natCast,sub_self]
  have div := minpoly.isIntegrallyClosed_dvd (h.isIntegral (NeZero.pos N)) zero
  rw [← cyclotomic_eq_minpoly h (NeZero.pos N),cyclotomic_eq_minpoly hz (NeZero.pos N)] at div
  have v := aeval_eq_zero_of_dvd_aeval_eq_zero div (minpoly.aeval ℤ ζ)
  rwa [eval hz,sub_eq_zero] at v

lemma cut_prime_power {p k : ℕ} [hp : Fact p.Prime]
    {S T : Finset (ZMod (p^(k+1)))} (dual : IsFormallyDual S T) (s : IsPrimitive S)
    (div : T.card * p^2 ∣ S.card^2) : False := by
  obtain ⟨r,hr⟩ := div
  let m := p^2 * (r * nu T 1)
  have value : ‖∑ x ∈ S, chi (p^(k+1)) 1 x‖^2 = (m : ℝ) := by
    apply mul_left_cancel₀ (show (T.card : ℝ) ≠ 0 from
      Nat.cast_ne_zero.mpr dual.2.1.card_pos.ne')
    rw [dual.2.2]
    have e : S.card^2 * nu T 1 = T.card * m := by rw [hr]; unfold m; ring
    exact_mod_cast e
  let K := CyclotomicField (p^(k+1)) ℚ
  have : IsCyclotomicExtension {p^(k+1)} ℚ K :=
    CyclotomicField.isCyclotomicExtension _ _
  have hz := IsCyclotomicExtension.zeta_spec (p^(k+1)) ℚ K
  have hn : 1 < p^(k+1) := one_lt_pow₀ hp.out.one_lt (by omega)
  have eq : (∑ x ∈ S, hz.toInteger ^ x.val) * (∑ x ∈ S, hz.inv.toInteger ^ x.val) =
      (m : 𝓞 K) := by
    apply RingOfIntegers.ext
    simp only [map_mul,map_pow,map_natCast,map_sum]
    exact norm_transport hn S m value hz
  have d : (p : 𝓞 K)^2 ∣ (∑ x ∈ S, hz.toInteger ^ x.val) *
      (∑ x ∈ S, hz.inv.toInteger ^ x.val) := by
    rw [eq]
    unfold m
    rw [Nat.cast_mul,Nat.cast_pow]
    exact dvd_mul_right _ _
  have ass := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k hz
  rw [Ideal.map_span,Set.image_singleton,map_natCast,Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at ass
  exact (ramified_split hz.zeta_sub_one_prime _ ass d).elim
    (sum_not_divisible s hz) (sum_not_divisible s hz.inv)

/-- Exclude any prime power once the larger set is known to have
composite size. The size product suffices for the needed divisibility. -/
lemma exclude_power {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (dual : IsFormallyDual S T) (t : IsPrimitive T)
    (ord : S.card ≤ T.card) (big : 2 ≤ T.card) (comp : ¬ T.card.Prime)
    (p k : ℕ) (hp : p.Prime) (e : N = p^(k+1)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  subst N
  have mul := card_mul_card_eq dual
  obtain ⟨a,_,sa⟩ := (Nat.dvd_prime_pow hp).mp (show S.card ∣ p^(k+1) from ⟨T.card,mul.symm⟩)
  obtain ⟨b,_,tb⟩ := (Nat.dvd_prime_pow hp).mp (show T.card ∣ p^(k+1) from
    ⟨S.card,mul.symm.trans (mul_comm _ _)⟩)
  have ab : a ≤ b := by
    rw [sa,tb] at ord
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp ord
  have two : 2 ≤ b := by
    by_contra! small
    interval_cases b
    · simp [tb] at big
    · exact comp (by simpa [tb] using hp)
  apply cut_prime_power (isFormallyDual_symm dual) t
  rw [sa,tb,← pow_add,← pow_mul]
  exact pow_dvd_pow p (by omega)

end PrimePowers


variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

lemma diff_pos {y : ZMod N} : 0 < nu S y ↔ ∃ a ∈ S, ∃ b ∈ S, a-b = y := by
  rw [nu, card_pos]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨ab,e⟩ := mem_filter.mp h
    exact ⟨a,(mem_product.mp ab).1,b,(mem_product.mp ab).2,e.symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩

omit [NeZero N] in
/-- For any nontrivial quotient a primitive set meets two distinct fibers. -/
lemma separate (s : IsPrimitive S) (ne : S.Nonempty) {R : Type} [Ring R] [Nontrivial R]
    (f : ZMod N →+* R) : ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y := by
  obtain ⟨y,hy⟩ := ne
  have proper : f.toAddMonoidHom.ker ≠ ⊤ := by
    intro eq
    have h : (1 : ZMod N) ∈ f.toAddMonoidHom.ker := by rw [eq]; trivial
    exact one_ne_zero ((map_one f).symm.trans (AddMonoidHom.mem_ker.mp h))
  by_contra! h
  exact s.1 _ proper y fun x hx => AddMonoidHom.mem_ker.mpr (show f (x-y) = 0 by
    rw [map_sub,h x hx y hy,sub_self])

/-- Unit orbits persist after projecting the differences to a divisor. -/
lemma projected_cover (dual : IsFormallyDual S T) {m : ℕ} [NeZero m] (hm : m ∣ N)
    (hit : ∃ a ∈ S, ∃ b ∈ S, IsUnit (ZMod.castHom hm (ZMod m) (a-b))) :
    ∀ w : (ZMod m)ˣ, ∃ x ∈ S, ∃ y ∈ S,
      ZMod.castHom hm (ZMod m) x - ZMod.castHom hm (ZMod m) y = ↑w := by
  obtain ⟨a,ha,b,hb,v,hv⟩ := hit
  intro w
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hm (w * v⁻¹)
  have pos : 0 < nu S ((u : ZMod N)*(a-b)) := by
    rw [unit_invariance N T S (isFormallyDual_symm dual)]
    exact diff_pos.mpr ⟨a,ha,b,hb,rfl⟩
  obtain ⟨x,hx,y,hy,e⟩ := diff_pos.mp pos
  refine ⟨x,hx,y,hy,?_⟩
  rw [← map_sub,e,map_mul,← hv]
  change ((ZMod.unitsMap hm u : (ZMod m)ˣ) : ZMod m) * ↑v = _
  rw [hu,← Units.val_mul,inv_mul_cancel_right]

lemma square_dvd (dual : IsFormallyDual S T) (s : IsPrimitive S) (p : ℕ)
    (hp : p.Prime) (size : S.card = p) : p^2 ∣ N := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < S.card by rw [size]; exact hp.one_lt)
  have pos : 0 < nu S (a-b) := diff_pos.mpr ⟨a,ha,b,hb,rfl⟩
  obtain ⟨dvd,lt⟩ := integral_bound N T S (isFormallyDual_symm dual) s (a-b)
  rw [size] at dvd lt
  have ht : p ∣ T.card := by
    rcases hp.dvd_mul.mp dvd with h|h
    · exact hp.dvd_of_dvd_pow h
    · exact (lt (sub_ne_zero.mpr ne) |>.not_ge) (Nat.le_of_dvd pos h) |>.elim
  rw [← card_mul_card_eq dual,size,sq]
  exact Nat.mul_dvd_mul_left p ht

lemma power_hit (s : IsPrimitive S) (ne : S.Nonempty)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (h : p^k ∣ N) :
    ∃ a ∈ S, ∃ b ∈ S, IsUnit (ZMod.castHom h (ZMod (p^k)) (a-b)) := by
  have : Fact p.Prime := ⟨hp⟩
  have dp : p ∣ N := (dvd_pow_self p hk.ne').trans h
  obtain ⟨x,hx,y,hy,e⟩ := separate s ne (ZMod.castHom dp (ZMod p))
  refine ⟨x,hx,y,hy,?_⟩
  have nd : ¬ p ∣ (x-y).val := by
    intro dvd
    apply e
    have eq := (ZMod.natCast_eq_zero_iff (x-y).val p).mpr dvd
    have cast : ZMod.castHom dp (ZMod p) (x-y) = 0 := by
      rw [← ZMod.natCast_zmod_val (x-y),map_natCast,eq]
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans cast)
  rw [← ZMod.natCast_zmod_val (x-y),map_natCast,ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right k

lemma size_two (dual : IsFormallyDual S T) (s : IsPrimitive S)
    (two : S.card = 2) (div : 4 ∣ N) : N = 4 := by
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp two
  have annihilate (c : ZMod N) (eq : c * (a-b) = 0) : c = 0 := by
    by_contra hc
    let f := AddMonoidHom.mulLeft c
    have proper : f.ker ≠ ⊤ := by
      intro h
      have mem : (1 : ZMod N) ∈ f.ker := by rw [h]; trivial
      have g : c * 1 = 0 := AddMonoidHom.mem_ker.mp mem
      exact hc (by simpa using g)
    apply s.1 _ proper b
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact AddMonoidHom.mem_ker.mpr eq
    · rw [sub_self]; exact AddSubgroup.zero_mem _
  obtain ⟨k,hk⟩ := div
  have hn := NeZero.pos N
  have : Fact (1 < N) := ⟨by omega⟩
  let c := (2 : ZMod N) * k + 1
  have vanish : c * c = 1 := by
    have e : ((4*k : ℕ) : ZMod N) = 0 := by rw [← hk,ZMod.natCast_self]
    push_cast at e
    unfold c
    linear_combination (↑k+1)*e
  let u : (ZMod N)ˣ := ⟨c,c,vanish,vanish⟩
  have pos : 0 < nu ({a,b} : Finset (ZMod N)) ((u : ZMod N)*(a-b)) := by
    rw [unit_invariance N T _ (isFormallyDual_symm dual)]
    exact diff_pos.mpr ⟨a,by simp,b,by simp,rfl⟩
  obtain ⟨x,hx,y,hy,e⟩ := diff_pos.mp pos
  have nz : c * (a-b) ≠ 0 := fun h => u.ne_zero (annihilate _ h)
  change x-y = c*(a-b) at e
  simp only [mem_insert,mem_singleton] at hx hy
  have cases : c = 1 ∨ c = -1 := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (nz (e.symm.trans (sub_self _))).elim
    · left
      exact sub_eq_zero.mp (annihilate _ (by rw [sub_mul,one_mul,← e,sub_self]))
    · right
      exact sub_eq_zero.mp (annihilate _ (by rw [sub_mul,neg_one_mul,← e,neg_sub,sub_self]))
    · exact (nz (e.symm.trans (sub_self _))).elim
  rcases cases with one|neg
  · have d : N ∣ 2*k := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      exact add_right_cancel (one.trans (zero_add _).symm)
    have := Nat.le_of_dvd (by omega) d
    omega
  · have d : N ∣ 2*k+2 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      unfold c at neg
      linear_combination neg
    have := Nat.le_of_dvd (by omega) d
    omega

lemma prime_size (dual : IsFormallyDual S T) (s : IsPrimitive S)
    (hp : S.card.Prime) : N = 4 := by
  have h := square_dvd dual s _ hp rfl
  have nz : NeZero S.card := ⟨hp.ne_zero⟩
  have e := transversal hp S rfl (ZMod.castHom h (ZMod (S.card^2)))
    (projected_cover dual h (power_hit s dual.1 hp (by decide) h))
  apply size_two dual s e
  simpa [e] using h

/-- The count in a projected fiber is independent of the chosen unit.
Elements of S are counted with repetition in the projection. -/
lemma unit_fiber (dual : IsFormallyDual S T) {m : ℕ} [NeZero m] (hm : m ∣ N)
    (u : (ZMod m)ˣ) :
    let F := ZMod.castHom hm (ZMod m)
    let g := fun a : ZMod N × ZMod N => F a.1 - F a.2
    ((S ×ˢ S).filter fun a => g a = 1).card =
    ((S ×ˢ S).filter fun a => g a = ↑u).card := by
  intro F g
  let A := fun z : ZMod m => ∑ y : ZMod N, if F y = z then nu S y else 0
  have eq (z : ZMod m) : ((S ×ˢ S).filter fun a => g a = z).card = A z := by
    unfold A
    rw [← sum_filter]
    let diff := fun a : ZMod N × ZMod N => a.1 - a.2
    have e (y : ZMod N) : nu S y = ((S ×ˢ S).filter fun a => diff a = y).card := by
      unfold nu
      congr 1
      ext a
      simp only [mem_filter,diff,eq_comm]
    simp_rw [e]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext a
    simp only [mem_filter,mem_univ,true_and,diff,g,map_sub]
  rw [eq,eq]
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hm u
  have e : F v = (u : ZMod m) := congrArg Units.val hv
  apply Fintype.sum_equiv v.mulLeft
  intro x
  change (if F x = 1 then nu S x else 0) =
    if F (↑v*x) = ↑u then nu S (↑v*x) else 0
  rw [unit_invariance N T S (isFormallyDual_symm dual),map_mul,e]
  have iff : (u : ZMod m) * F x = ↑u ↔ F x = 1 := by
    simpa using (u.isUnit.mul_right_inj (b := F x) (c := 1))
  simp only [iff]

/-- Cauchy's inequality for the number of collisions in a finite quotient. -/
lemma collision_bound {α : Type} (A : Finset α) {d : ℕ} [NeZero d] (f : α → ZMod d) :
    A.card^2 ≤ d * ((A ×ˢ A).filter fun a => f a.1 = f a.2).card := by
  let c := fun z : ZMod d => (A.filter fun x => f x = z).card
  have first : ∑ z, c z = A.card := by
    unfold c
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  let D := (A ×ˢ A).filter fun a => f a.1 = f a.2
  have second : ∑ z, c z ^ 2 = D.card := by
    have e (z : ZMod d) :
        c z ^ 2 = (D.filter fun a => f a.1 = z).card := by
      unfold c
      rw [sq,← card_product,← filter_product]
      congr 1
      ext a
      simp only [mem_filter,D]
      grind
    simp_rw [e]
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod d => (1 : ℕ)) c
  simpa only [one_mul,first,one_pow,sum_const,card_univ,ZMod.card,
    smul_eq_mul,mul_one,second] using h

lemma quotient_bound (dual : IsFormallyDual S T) {d m : ℕ} [NeZero m] (hm : m ∣ N)
    (hd : d ∣ m) (big : 1 < d) :
    let F := ZMod.castHom hm (ZMod m)
    d * m.totient * ((S ×ˢ S).filter fun a => F a.1 - F a.2 = 1).card
      ≤ (d-1)*S.card^2 := by
  intro F
  have : Fact (1 < d) := ⟨big⟩
  let R := ZMod.castHom hd (ZMod d)
  let g := fun a : ZMod N × ZMod N => F a.1 - F a.2
  let U := univ.image (fun u : (ZMod m)ˣ => (u : ZMod m))
  let C := fun z : ZMod m => ((S ×ˢ S).filter fun a => g a = z).card
  have eq : ∑ z ∈ U, C z = m.totient * C 1 := by
    have inj : Function.Injective (fun u : (ZMod m)ˣ => (u : ZMod m)) :=
      fun _ _ h => Units.ext h
    have e (z : ZMod m) (hz : z ∈ U) : C z = C 1 := by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      exact (unit_fiber dual hm u).symm
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
    unfold U
    rw [card_image_of_injective _ inj, card_univ, ZMod.card_units_eq_totient]
  let f := fun x => R (F x)
  let coll := fun a : ZMod N × ZMod N => f a.1 = f a.2
  have le : m.totient * C 1 ≤ ((S ×ˢ S).filter fun a => ¬ coll a).card := by
    rw [← eq]
    unfold C
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro a ha
    obtain ⟨mem,h⟩ := mem_filter.mp ha
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem,fun bad => (u.isUnit.map R).ne_zero ?_⟩
    rw [hu]
    unfold g
    rw [map_sub]
    exact sub_eq_zero.mpr bad
  have total := card_filter_add_card_filter_not (s := S ×ˢ S) coll
  rw [card_product,← sq] at total
  have cc : S.card^2 ≤ d*((S ×ˢ S).filter coll).card := collision_bound S f
  have lower := Nat.mul_le_mul_left d (Nat.add_le_add_left le ((S ×ˢ S).filter coll).card)
  rw [total,mul_add] at lower
  change d * m.totient * C 1 ≤ _
  rw [Nat.sub_mul,one_mul,mul_assoc]
  omega

/-- Two nonconstant functions differ simultaneously on some pair. -/
lemma joint_separation {α β γ : Type} {A : Finset α} (f : α → β) (g : α → γ)
    (hf : ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) (hg : ∃ x ∈ A, ∃ y ∈ A, g x ≠ g y) :
    ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y ∧ g x ≠ g y := by
  obtain ⟨a,ha,b,hb,ab⟩ := hf
  obtain ⟨c,hc,d,hd,cd⟩ := hg
  by_cases e : g a = g b
  · obtain ⟨x,hx,nx⟩ : ∃ x ∈ A, g a ≠ g x := by
      by_cases h : g a = g c
      · exact ⟨d,hd,h.symm ▸ cd⟩
      · exact ⟨c,hc,h⟩
    by_cases h : f a = f x
    · exact ⟨b,hb,x,hx,fun h' => ab (h.trans h'.symm),e ▸ nx⟩
    · exact ⟨a,ha,x,hx,h,nx⟩
  · exact ⟨a,ha,b,hb,ab,e⟩

lemma two_hit (s : IsPrimitive S) (ne : S.Nonempty)
    {p q a b m : ℕ} [NeZero m] (hp : p.Prime) (hq : q.Prime)
    (e : m = p^(a+1)*q^(b+1)) (hm : m ∣ N) :
    ∃ x ∈ S, ∃ y ∈ S, IsUnit (ZMod.castHom hm (ZMod m) (x-y)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have dp : p ∣ N := by
    apply dvd_trans _ hm
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have dq : q ∣ N := by
    apply dvd_trans _ hm
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom dq (ZMod q)
  obtain ⟨x,hx,y,hy,xp,xq⟩ :=
    joint_separation f g (separate s ne f) (separate s ne g)
  refine ⟨x,hx,y,hy,?_⟩
  have cop {r : ℕ} (hr : r.Prime) (dr : r ∣ N)
      (h : ZMod.castHom dr (ZMod r) x ≠ ZMod.castHom dr (ZMod r) y) :
      (x-y).val.Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro div
    apply h
    rw [← sub_eq_zero,← map_sub,← ZMod.natCast_zmod_val (x-y),map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr div
  rw [← ZMod.natCast_zmod_val (x-y),map_natCast,ZMod.isUnit_iff_coprime,e]
  exact ((cop hp dp xp).pow_right _).mul_right ((cop hq dq xq).pow_right _)

lemma positive_count (dual : IsFormallyDual S T) {m : ℕ} [NeZero m] (hm : m ∣ N)
    (hit : ∃ a ∈ S, ∃ b ∈ S, IsUnit (ZMod.castHom hm (ZMod m) (a-b))) :
    let F := ZMod.castHom hm (ZMod m)
    0 < ((S ×ˢ S).filter fun a => F a.1 - F a.2 = 1).card := by
  intro F
  obtain ⟨x,hx,y,hy,e⟩ := projected_cover dual hm hit 1
  exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩⟩

lemma prime_projection (dual : IsFormallyDual S T) (s : IsPrimitive S)
    {p k : ℕ} (hp : p.Prime) (hm : p^(k+1) ∣ N) : p^(k+1) ≤ S.card^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have bound := quotient_bound dual hm (dvd_pow_self p (by omega)) hp.one_lt
  have pos := positive_count dual hm (power_hit s dual.1 hp (by omega) hm)
  have le := (Nat.le_mul_of_pos_right _ pos).trans bound
  rw [Nat.totient_prime_pow_succ hp,← mul_assoc,mul_comm _ (p-1),mul_comm p,← pow_succ] at le
  exact Nat.le_of_mul_le_mul_left le (by have := hp.two_le; omega)

/-- For a quotient supported on two primes, the larger prime gives
a stringent bound on the multiplicity of each invertible difference. -/
lemma double_projection (dual : IsFormallyDual S T) (s : IsPrimitive S)
    {p q a b m : ℕ} [NeZero m] (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (e : m = p^(a+1)*q^(b+1)) (hm : m ∣ N) :
    let F := ZMod.castHom hm (ZMod m)
    let r := ((S ×ˢ S).filter fun z => F z.1 - F z.2 = 1).card
    0 < r ∧ (q-1) * m * r ≤ q * S.card^2 := by
  intro F r
  refine ⟨positive_count dual hm (two_hit s dual.1 hp hq e hm),?_⟩
  have dp : p ∣ m := by rw [e]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have le : p * m.totient * r ≤ (p-1) * S.card^2 := quotient_bound dual hm dp hp.one_lt
  have cop := ((Nat.coprime_primes hp hq).mpr lt.ne).pow_left (a+1)
  have eq : (p-1)*((q-1)*m*r) = q*(p*m.totient*r) := by
    rw [e,Nat.totient_mul (cop.pow_right _),Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hq,pow_succ,pow_succ]
    ring
  apply Nat.le_of_mul_le_mul_left (c := p-1) _ (by have := hp.two_le; omega)
  rw [eq,mul_left_comm (p-1)]
  exact Nat.mul_le_mul_left _ le

lemma at_full_order (dual : IsFormallyDual S T) (s : IsPrimitive S)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (e : N = p^(a+1)*q^(b+1)) :
    0 < nu S 1 ∧ (q-1) * T.card * nu S 1 ≤ q * S.card := by
  have h := double_projection dual s hp hq lt e (dvd_refl N)
  have eq : ((S ×ˢ S).filter fun z => ZMod.castHom (dvd_refl N) (ZMod N) z.1 -
      ZMod.castHom (dvd_refl N) (ZMod N) z.2 = 1).card = nu S 1 := by
    have id (z : ZMod N) : ZMod.castHom (dvd_refl N) (ZMod N) z = z := by
      rw [← ZMod.natCast_zmod_val z,map_natCast]
    unfold nu
    congr 1
    ext z
    simp only [mem_filter,id,eq_comm]
  obtain ⟨pos,le⟩ := h
  rw [eq] at pos le
  refine ⟨pos,Nat.le_of_mul_le_mul_left (c := S.card) ?_ dual.1.card_pos⟩
  calc
    _ = (q-1) * (S.card*T.card) * nu S 1 := by ring
    _ = (q-1) * N * nu S 1 := by rw [card_mul_card_eq dual]
    _ ≤ q * S.card^2 := le
    _ = _ := by ring

lemma relax_ratio {u v q k : ℕ} (h : (q-1)*u ≤ q*v) (hk : k+1 ≤ q) :
    k*u ≤ (k+1)*v := by
  by_contra! bad
  have uv : v < u := by
    by_contra! hle
    exact bad.not_ge (Nat.mul_le_mul (Nat.le_succ k) hle)
  have e : q = q-1+1 := by omega
  have le : k ≤ q-1 := by omega
  nlinarith

/-- A factor absent from the smaller set could only be 2. In that
case the two sizes would be a power of q and twice a power of q,
which contradicts their ratio. -/
lemma no_missing {p q a b s t r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (mul : s*t = p^(a+1)*q^(b+1)) (sp : 0 < s) (ord : s ≤ t)
    (le : 2*t ≤ 3*s) (ht : t ∣ s^2*r) (pos : 0 < r) (small : r ≤ 2)
    (dt : p ∣ t) : p ∣ s := by
  by_contra miss
  have dr := (hp.dvd_mul.mp (dt.trans ht)).resolve_left
    (fun dvd => miss (hp.dvd_of_dvd_pow dvd))
  have := hp.two_le
  have := Nat.le_of_dvd pos dr
  have p2 : p = 2 := by omega
  have r2 : r = 2 := by omega
  have cop := (hp.coprime_iff_not_dvd.mpr miss).symm.pow_right (a+1)
  have sq := cop.dvd_of_dvd_mul_left (show s ∣ p^(a+1)*q^(b+1) from ⟨t,mul.symm⟩)
  obtain ⟨i,_,si⟩ := (Nat.dvd_prime_pow hq).mp sq
  obtain ⟨u,tu⟩ := dt
  rw [tu,p2,r2,mul_comm (s^2) 2] at ht
  have us := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ht
  rw [si,← pow_mul] at us
  obtain ⟨j,_,uj⟩ := (Nat.dvd_prime_pow hq).mp us
  rw [p2] at tu
  have up : 0 < u := by omega
  by_cases ij : i ≤ j
  · have su : s ≤ u := by
      rw [si,uj]
      exact Nat.pow_le_pow_right hq.pos ij
    omega
  · have qu : q*u ≤ s := by
      rw [si,uj,mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right hq.pos (by omega)
    have := Nat.mul_le_mul_right u (show 3 ≤ q by omega)
    omega

lemma two_sizes (dual : IsFormallyDual S T) (s : IsPrimitive S) (t : IsPrimitive T)
    (ord : S.card ≤ T.card) {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (e : N = p^(a+1)*q^(b+1)) :
    p*q ∣ S.card ∧ p*q ∣ T.card ∧ (q-1)*T.card ≤ q*S.card ∧ nu S 1 = 1 ∧
    (nu T 1 = 1 ∨ (q = 3 ∧ nu T 1 = 2)) ∧ S.card ∣ T.card^2 ∧
    T.card ∣ S.card^2 * nu T 1 := by
  have rev := isFormallyDual_symm dual
  have mul := (card_mul_card_eq dual).trans e
  obtain ⟨posS,lS⟩ := at_full_order dual s hp hq lt e
  obtain ⟨posT,lT⟩ := at_full_order rev t hp hq lt e
  have sp := dual.1.card_pos
  have q3 : 3 ≤ q := by have := hp.two_le; omega
  rw [mul_assoc] at lS lT
  have ls := relax_ratio lS q3
  have lt' := relax_ratio lT q3
  have one : nu S 1 = 1 := by
    by_contra h
    have := Nat.mul_le_mul_left T.card (show 2 ≤ nu S 1 by omega)
    omega
  rw [one,mul_one] at ls lS
  have two : nu T 1 ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left S.card (show 3 ≤ nu T 1 by omega)
    omega
  have what : nu T 1 = 1 ∨ (q = 3 ∧ nu T 1 = 2) := by
    by_cases h : q = 3
    · omega
    have q4 : 3+1 ≤ q := by omega
    have s4 := relax_ratio lS q4
    have t4 := relax_ratio lT q4
    left
    by_contra nn
    have := Nat.mul_le_mul_left S.card (show 2 ≤ nu T 1 by omega)
    omega
  have ds := (integral_bound N T S rev s 1).1
  rw [one,mul_one] at ds
  have dt := (integral_bound N S T dual t 1).1
  have big {r : ℕ} (hr : r.Prime) (div : r ∣ S.card*T.card) : r ∣ T.card := by
    exact (hr.dvd_mul.mp div).elim (fun d => hr.dvd_of_dvd_pow (d.trans ds)) id
  have pt := big hp (by rw [mul]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have qt := big hq (by rw [mul]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
  have qs : q ∣ S.card := by
    rcases hq.dvd_mul.mp (qt.trans dt) with h|h
    · exact hq.dvd_of_dvd_pow h
    · have := Nat.le_of_dvd posT h
      omega
  have ps := no_missing hp hq lt mul sp ord ls dt posT two pt
  have cop := (Nat.coprime_primes hp hq).mpr lt.ne
  exact ⟨cop.mul_dvd_of_dvd_of_dvd ps qs,cop.mul_dvd_of_dvd_of_dvd pt qt,lS,one,what,ds,dt⟩

lemma common_factor (dual : IsFormallyDual S T) (s : IsPrimitive S)
    (large : 2 ≤ S.card) : 1 < Nat.gcd S.card T.card := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp large
  have pos : 0 < nu S (x-y) := diff_pos.mpr ⟨x,hx,y,hy,rfl⟩
  obtain ⟨dvd,lt⟩ := integral_bound N T S (isFormallyDual_symm dual) s (x-y)
  have ne : ¬ S.card.Coprime T.card := by
    intro cop
    exact (lt (sub_ne_zero.mpr xy)).not_ge
      (Nat.le_of_dvd pos ((cop.pow_right 2).dvd_of_dvd_mul_left dvd))
  have := Nat.gcd_pos_of_pos_left T.card dual.1.card_pos
  unfold Nat.Coprime at ne
  omega

lemma mixed_projection (dual : IsFormallyDual S T) (s : IsPrimitive S)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (hm : p^(a+1)*q^(b+1) ∣ N) : (q-1)*(p^(a+1)*q^(b+1)) ≤ q*S.card^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨pos,le⟩ := double_projection dual s hp hq lt rfl hm
  exact (Nat.le_mul_of_pos_right _ pos).trans le

/-- Only the case in which *both* sets have both prime factors remains.
The smaller set realizes each invertible difference exactly once, and the
larger set can have multiplicity two only for the primes 2 and 3. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (p q a b : ℕ), p.Prime → q.Prime → p < q →
    N = p^(a+1)*q^(b+1) → ∀ (S T : Finset (ZMod N)),
    IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N → S.card ≤ T.card →
    p*q ∣ S.card → p*q ∣ T.card → (q-1)*T.card ≤ q*S.card →
    nu S 1 = 1 → (nu T 1 = 1 ∨ (q = 3 ∧ nu T 1 = 2)) →
    S.card ∣ T.card^2 → T.card ∣ S.card^2 * nu T 1 → False

/-- With at least three distinct primes, the sets must have composite
sizes with a shared factor. Every one- and two-prime quotient must
satisfy the following bounds in terms of the smaller size. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 1 →
    (∀ p k : ℕ, p.Prime → N ≠ p^(k+1)) →
    (∀ p q a b : ℕ, p.Prime → q.Prime → p < q → N ≠ p^(a+1)*q^(b+1)) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N → 4 ≤ S.card → S.card ≤ T.card →
    ¬ S.card.Prime → ¬ T.card.Prime → 1 < Nat.gcd S.card T.card →
    (∀ p k : ℕ, p.Prime → p^(k+1) ∣ N → p^(k+1) ≤ S.card^2) →
    (∀ p q a b : ℕ, p.Prime → q.Prime → p < q → p^(a+1)*q^(b+1) ∣ N →
      (q-1)*(p^(a+1)*q^(b+1)) ≤ q*S.card^2) → False

lemma ordered (one : N ≠ 1) (four : N ≠ 4)
    (dual : IsFormallyDual S T) (s : IsPrimitive S) (t : IsPrimitive T)
    (ord : S.card ≤ T.card) (pair : H1) (many : H2) : False := by
  have hn := NeZero.pos N
  have lo := two_le_card_of_isPrimitive (by omega) s
  have rev := isFormallyDual_symm dual
  have sn : ¬ S.card.Prime := fun h => four (prime_size dual s h)
  have tn : ¬ T.card.Prime := fun h => four (prime_size rev t h)
  have big : 4 ≤ S.card := by
    by_contra! bad
    rcases (show S.card = 2 ∨ S.card = 3 by omega) with h|h <;>
      apply sn <;> rw [h] <;> decide
  have size := card_mul_card_eq dual
  apply many N one (fun p k hp => exclude_power dual t ord (lo.trans ord) tn p k hp)
    _ S T dual s t size big ord sn tn (common_factor dual s lo)
    (fun _ _ hp h => prime_projection dual s hp h)
    (fun _ _ _ _ hp hq lt h => mixed_projection dual s hp hq lt h)
  intro p q a b hp hq lt e
  obtain ⟨ps,pt,ratio,us,ut,ds,dt⟩ := two_sizes dual s t ord hp hq lt e
  exact pair N p q a b hp hq lt e S T dual s t size ord ps pt ratio us ut ds dt

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1.H2 := by
  intro pair many n _ one four _ _ A B dual s t
  rcases le_total A.card B.card with le|le
  · exact ordered one four dual s t le pair many
  · exact ordered one four (isFormallyDual_symm dual) t s le pair many

end OMA.R_arxiv_1804_06328_R1_H2_R2
