import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- A positive relative proportion of smooth blocks remains when the
eligible prime factors are restricted to a smaller power of the height. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 0 < C ∧
    ∀ P : ℕ, 2*k ≤ P → 4*(k+1)*C ∣ P →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      let M := P.factorial ^ (k+1)
      let X := M * (M * L^2)
      let a := fun u i : ℕ => M * (u+1) - 1 - i
      let S := (range (M * L^2)).filter fun u =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ a u i → p^2 ≤ 2 * a u i
      let E := fun u i => (a u i).primeFactors.filter fun p =>
        P < p ∧ p^2 ≤ a u i ∧ ¬ p^2 ∣ a u i
      let U := S.filter fun u => ∀ i ≤ k, ∀ p ∈ E u i, p^(4*(k+1)) ≤ X
      S.card ≤ C * U.card

/-- Single-column estimate, averaged over one band of primes at a time.
Count rows missing a carry in the first j-1 places against the total
number of eligible incidences, without conditioning on the other carries. -/
def H2 : Prop := by
  classical
  exact ∀ k : ℕ, 5 ≤ k → ∀ P : ℕ, 2*k ≤ P →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      let M := P.factorial ^ (k+1)
      let X := M * (M * L^2)
      let a := fun u i : ℕ => M * (u+1) - 1 - i
      let S := (range (M * L^2)).filter fun u =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ a u i → p^2 ≤ 2 * a u i
      let E := fun u i => (a u i).primeFactors.filter fun p =>
        P < p ∧ p^2 ≤ a u i ∧ ¬ p^2 ∣ a u i
      let U := S.filter fun u => ∀ i ≤ k, ∀ p ∈ E u i, p^(4*(k+1)) ≤ X
      let W := fun u i j => (E u i).filter fun p => Nat.log p X = j
      ∀ i ≤ k, ∀ j : ℕ, 4*(k+1) ≤ j →
        j^3 * (U.filter fun u => ∃ p ∈ W u i j,
          ∀ t : ℕ, t < j → 2 * ((a u i / p) % p^t) < p^t).card ≤
          ∑ u ∈ U, (W u i j).card

/-- Distinct primes in this band are strictly larger than X^(1/(j+1)).
The product of j+1 of them would already be too large. -/
lemma shell_card {a X j : ℕ} (ha : 0 < a) (hX : a ≤ X) :
    (a.primeFactors.filter fun p => Nat.log p X = j).card ≤ j := by
  let F := a.primeFactors.filter fun p => Nat.log p X = j
  have hd : (∏ p ∈ F, p) ∣ a :=
    (prod_dvd_prod_of_subset F a.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd a)
  have hx := ha.trans_le hX
  change F.card ≤ j
  by_contra! h
  have hprod : (∏ _p ∈ F, X) < ∏ p ∈ F, p^(j+1) := by
    refine prod_lt_prod_of_nonempty (fun _ _ => hx) ?_ (card_pos.mp (by omega))
    intro p hp
    obtain ⟨hp', hj⟩ := mem_filter.mp hp
    rw [← hj]
    exact Nat.lt_pow_succ_log_self (Nat.prime_of_mem_primeFactors hp').one_lt X
  rw [prod_const, prod_pow] at hprod
  exact (not_lt_of_ge ((Nat.pow_le_pow_left ((Nat.le_of_dvd ha hd).trans hX) (j+1)).trans
    (Nat.pow_le_pow_right hx h))) hprod

lemma carry_suffices {m p t : ℕ} (hp : p.Prime) (hc : p^t ≤ 2 * (m % p^t)) :
    p ∣ Nat.centralBinom m := by
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h, Nat.mod_one] at hc)
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero m)).mpr
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega)
    (show Nat.log p (2*m) < Nat.log p (2*m)+t+1 by omega)]
  apply card_pos.mpr
  refine ⟨t,mem_filter.mpr ⟨mem_Ico.mpr ⟨ht, by omega⟩, ?_⟩⟩
  rwa [show 2*m-m = m by omega, ← two_mul]

lemma shell_tail (D J : ℕ) (hD : 0 < D) :
    (∑ j ∈ Ico D (J+D), 1 / (j:ℚ)^2) ≤ 2 / (D:ℚ) := by
  let f : ℕ → ℚ := fun j => -(2 / (j:ℚ))
  calc
    _ ≤ ∑ j ∈ Ico D (J+D), (f (j+1) - f j) := by
      apply sum_le_sum
      intro j hj
      have h1 : (1:ℚ) ≤ j := by exact_mod_cast hD.trans_le (mem_Ico.mp hj).1
      have h0 : (0:ℚ) < j := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith
    _ = f (J+D) - f D := sum_Ico_sub f (by omega)
    _ ≤ _ := by
      unfold f
      have : (0:ℚ) ≤ 2 / ↑(J+D) := by positivity
      linarith

/-- A bound on each band separately suffices. Summing over the bands
costs at most 2/D per column, even if the failures overlap arbitrarily. -/
lemma count_losses {k X N : ℕ} (B : ℕ → ℕ → Finset ℕ)
    (h : ∀ i ≤ k, ∀ j : ℕ, 4*(k+1) ≤ j → j^3 * (B i j).card ≤ N*j) :
    2 * ((range (k+1)).biUnion fun i =>
      (Ico (4*(k+1)) (X+4*(k+1))).biUnion (B i)).card ≤ N := by
  let D := 4*(k+1)
  let J := Ico D (X+D)
  have hd : 0 < D := by unfold D; omega
  have col (i : ℕ) (hi : i ∈ range (k+1)) :
      (((J.biUnion (B i)).card : ℕ) : ℚ) ≤ (N:ℚ) * (2 / (D:ℚ)) := by
    have hu : (J.biUnion (B i)).card ≤ ∑ j ∈ J, (B i j).card := card_biUnion_le
    refine (Nat.cast_le.mpr hu).trans ?_
    rw [Nat.cast_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (shell_tail D X hd) (Nat.cast_nonneg N))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    have hjd := (mem_Ico.mp hj).1
    have hj0 := hd.trans_le hjd
    have hq : (0:ℚ) < j := by exact_mod_cast hj0
    have hb := h i (Nat.le_of_lt_succ (mem_range.mp hi)) j hjd
    have hh : (j:ℚ)^3 * (B i j).card ≤ (N:ℚ)*j := by exact_mod_cast hb
    apply le_of_mul_le_mul_left _ (pow_pos hq 3)
    rw [← mul_div_assoc, mul_one]
    field_simp
    nlinarith
  let F (i : ℕ) := J.biUnion (B i)
  have hsum : ((((range (k+1)).biUnion F).card : ℕ) : ℚ) ≤
      ((k:ℚ)+1) * ((N:ℚ) * (2 / (D:ℚ))) := by
    have hu : ((range (k+1)).biUnion F).card ≤ ∑ i ∈ range (k+1), (F i).card :=
      card_biUnion_le
    refine (Nat.cast_le.mpr hu).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum col).trans_eq (by simp)
  have he : 2 * (((k:ℚ)+1) * ((N:ℚ) * (2 / (D:ℚ)))) = N := by
    unfold D
    push_cast
    field_simp
    ring
  have hf := (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℚ) ≤ 2)).trans_eq he
  change 2 * ((range (k+1)).biUnion F).card ≤ N
  exact_mod_cast hf

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hretain hband k hk
  obtain ⟨C, hC, hc⟩ := hretain k hk
  refine ⟨C*2, by positivity, ?_⟩
  intro P hP hdiv
  have hdiv' : 4*(k+1)*C ∣ P := by
    rw [← Nat.mul_assoc (4*(k+1)) C 2] at hdiv
    exact dvd_trans (dvd_mul_right _ 2) hdiv
  obtain ⟨L₁,h₁⟩ := hc P hP hdiv'
  obtain ⟨L₂,h₂⟩ := hband k hk P hP
  refine ⟨max L₁ L₂, ?_⟩
  intro L hL
  let M := P.factorial ^ (k+1)
  let X := M * (M * L^2)
  let a := fun u i : ℕ => M * (u+1) - 1 - i
  let S := (range (M * L^2)).filter fun u =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ a u i → p^2 ≤ 2 * a u i
  let E := fun u i => (a u i).primeFactors.filter fun p =>
    P < p ∧ p^2 ≤ a u i ∧ ¬ p^2 ∣ a u i
  let U := S.filter fun u => ∀ i ≤ k, ∀ p ∈ E u i, p^(4*(k+1)) ≤ X
  let W := fun u i j => (E u i).filter fun p => Nat.log p X = j
  let B := fun i j => U.filter fun u => ∃ p ∈ W u i j,
    ∀ t : ℕ, t < j → 2 * ((a u i / p) % p^t) < p^t
  let D := 4*(k+1)
  let Bad := (range (k+1)).biUnion fun i => (Ico D (X+D)).biUnion (B i)
  let G := S.filter fun u => ∀ i ≤ k, ∀ p : ℕ, p.Prime → P < p → p^2 ≤ a u i →
    p ∣ a u i → ¬ p^2 ∣ a u i → p ∣ Nat.centralBinom (a u i / p)
  have hs : S.card ≤ C * U.card := h₁ L (le_trans (le_max_left _ _) hL)
  have hw (u : ℕ) (hu : u ∈ U) (i j : ℕ) : (W u i j).card ≤ j := by
    have ht : u < M * L^2 :=
      mem_range.mp (mem_filter.mp (mem_filter.mp hu).1).1
    have hx : a u i ≤ X := (Nat.sub_le _ _).trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left M ht))
    by_cases hz : a u i = 0
    · simp [W, E, hz]
    have sub : W u i j ⊆ (a u i).primeFactors.filter fun p => Nat.log p X = j := by
      intro p hp
      obtain ⟨hep,hj⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hep).1,hj⟩
    exact (card_le_card sub).trans (shell_card (Nat.pos_of_ne_zero hz) hx)
  have hbad : 2 * Bad.card ≤ U.card := by
    apply count_losses (X := X) B
    intro i hi j hj
    have hb : j^3 * (B i j).card ≤ ∑ u ∈ U, (W u i j).card :=
      h₂ L (le_trans (le_max_right _ _) hL) i hi j hj
    refine hb.trans ?_
    simpa only [smul_eq_mul] using
      sum_le_card_nsmul U (fun u => (W u i j).card) j (fun u hu => hw u hu i j)
  have hsub : U ⊆ G ∪ Bad := by
    intro u hu
    refine mem_union.mpr (or_iff_not_imp_left.mpr ?_)
    intro hn
    obtain ⟨huS,small⟩ := mem_filter.mp hu
    have fail := fun hgood => hn (mem_filter.mpr ⟨huS,hgood⟩)
    change ¬ (∀ i ≤ k, ∀ p : ℕ, p.Prime → P < p → p^2 ≤ a u i →
      p ∣ a u i → ¬ p^2 ∣ a u i → p ∣ Nat.centralBinom (a u i / p)) at fail
    push Not at fail
    obtain ⟨i,hi,p,hp,hbig,hpow,hpa,hsq,hnc⟩ := fail
    have ha : 0 < a u i := lt_of_lt_of_le (pow_pos hp.pos _) hpow
    have hep : p ∈ E u i :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩,hbig,hpow,hsq⟩
    have hd : D ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt (small i hi p hep)
    have hlt : Nat.log p X < X+D := (Nat.log_le_self p X).trans_lt
      (Nat.lt_add_of_pos_right (by unfold D; omega))
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨Nat.log p X,mem_Ico.mpr ⟨hd,hlt⟩,mem_filter.mpr
        ⟨hu,p,mem_filter.mpr ⟨hep,rfl⟩,?_⟩⟩⟩
    intro t _
    exact lt_of_not_ge fun he => hnc (carry_suffices hp he)
  have hcover := (card_le_card hsub).trans (card_union_le G Bad)
  have hhalf : U.card ≤ 2 * G.card := by omega
  change S.card ≤ C*2 * G.card
  rw [Nat.mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left _ hhalf)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
