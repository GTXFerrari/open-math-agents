import OMAReductions.R_mse_1838931_R2

-- Reduction mse-1838931.R2.H2.R1 of step mse-1838931.R2.H2
-- Credit: @GTXFerrari

namespace OMA.R_mse_1838931_R2_H2_R1

open Finset

/-- Number of factorial visits to residues whose least prime factor
exceeds p^(4/9). The right hand side counts visits with multiplicity. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 256 < p →
    ¬ (7 < p ∧ ∃ q : ℕ, q.Prime ∧ q < p ∧ p ∣ 24*q + 1) →
    let R := (Ico 2 p).filter fun r => p^4 < r.minFac^9
    let w := fun r => ((Ico 3 p).filter fun m => m.factorial % p = r).card
    2 * ((range p).filter Nat.Prime).card ≤ 3 * ∑ r ∈ R, w r

/-- A second moment bound on the same part of the residue interval. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 256 < p →
    ¬ (7 < p ∧ ∃ q : ℕ, q.Prime ∧ q < p ∧ p ∣ 24*q + 1) →
    let R := (Ico 2 p).filter fun r => p^4 < r.minFac^9
    let w := fun r => ((Ico 3 p).filter fun m => m.factorial % p = r).card
    2 * (∑ r ∈ R, (w r)^2) ≤ 5 * ∑ r ∈ R, w r

/-- A separate counting problem on products of two primes, independent
of the factorials. The count includes prime squares. -/
def H3 : Prop := by
  classical
  exact ∀ p : ℕ, p.Prime → 256 < p →
    4 * ((Ico 2 p).filter fun r => ∃ a b : ℕ,
      a.Prime ∧ b.Prime ∧ a ≤ b ∧ p^4 < a^9 ∧ r = a*b).card ≤
      ((range p).filter Nat.Prime).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69820c103303012bd47f17040a407c50c4720e1f/reductions/mse-1838931.R1.H2.R2.lean#L77-L79 (via LTS Wiki)
private theorem finiteWitness : ∀ prime : Fin 257, prime.val.Prime → 5 < prime.val →
    ∃ index : Fin 25, 2 < index.val ∧ index.val < prime.val ∧ (index.val.factorial % prime.val).Prime := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69820c103303012bd47f17040a407c50c4720e1f/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

lemma rough_cube {r p : ℕ} (hr : r < p) (h : p^4 < r.minFac^9) :
    r < r.minFac^3 := by
  by_contra! hbad
  have he : r.minFac^9 ≤ p^4 := calc
    _ = (r.minFac^3)^3 := by rw [← pow_mul]
    _ ≤ p^3 := Nat.pow_le_pow_left (hbad.trans hr.le) _
    _ ≤ p^4 := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hr) (by decide)
  exact h.not_ge he

/-- Any support covered by at most s residues satisfies this bound. -/
lemma collisions {R : Finset ℕ} (w : ℕ → ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ R, w r ≠ 0 → r ∈ S) :
    (∑ r ∈ R, w r)^2 ≤ S.card * ∑ r ∈ R, (w r)^2 := by
  let T := R.filter fun r => w r ≠ 0
  have hsub : T ⊆ S := fun r hr => hs r (mem_filter.mp hr).1 (mem_filter.mp hr).2
  have hv : ∑ r ∈ T, w r = ∑ r ∈ R, w r := by
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    by_contra h
    exact hn (mem_filter.mpr ⟨hx,h⟩)
  have hcs : (∑ r ∈ T, w r)^2 ≤ T.card * ∑ r ∈ T, (w r)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) w
  rw [← hv]
  exact hcs.trans (Nat.mul_le_mul (card_le_card hsub)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)))

lemma obstruction {v e n s : ℕ} (hn : 0 < n)
    (ha : 2*n ≤ 3*v) (hb : 2*e ≤ 5*v) (hc : 4*s ≤ n) (hd : v^2 ≤ s*e) : False := by
  have hv : 0 < v := by omega
  have h : 2*v ≤ 5*s := by
    apply Nat.le_of_mul_le_mul_right _ hv
    calc
      _ = 2*v^2 := by ring
      _ ≤ 2*(s*e) := Nat.mul_le_mul_left _ hd
      _ = s*(2*e) := by ring
      _ ≤ s*(5*v) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  omega

theorem main : H1 → H2 → H3 → OMA.R_mse_1838931_R2.H2 := by
  classical
  intro h₁ h₂ h₃ p hp h5 hex
  by_cases hsmall : p ≤ 256
  · obtain ⟨m,lo,hi,prime⟩ := finiteWitness ⟨p, by omega⟩ hp h5
    exact ⟨m.val.factorial % p,m.val,prime,Nat.mod_lt _ hp.pos,lo,hi,by simp [Nat.ModEq]⟩
  have hbig := lt_of_not_ge hsmall
  let R := (Ico 2 p).filter fun r => p^4 < r.minFac^9
  let w := fun r => ((Ico 3 p).filter fun m => m.factorial % p = r).card
  let S := (Ico 2 p).filter fun r => ∃ a b : ℕ,
    a.Prime ∧ b.Prime ∧ a ≤ b ∧ p^4 < a^9 ∧ r = a*b
  have hn : 0 < ((range p).filter Nat.Prime).card :=
    card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  by_contra hno
  apply obstruction hn (h₁ p hp hbig hex) (h₂ p hp hbig hex) (h₃ p hp hbig)
  apply collisions (R := R) w S
  intro r hr hnz
  obtain ⟨hi,hrough⟩ := mem_filter.mp hr
  obtain ⟨hr2,hrp⟩ := mem_Ico.mp hi
  have hc : ¬ r.Prime := by
    intro pr
    obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero hnz)
    obtain ⟨hm',he⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm'
    exact hno ⟨r,m,pr,hrp,hl,hu,by rw [Nat.ModEq,Nat.mod_eq_of_lt hrp]; exact he.symm⟩
  obtain ⟨b,hb,hle,he⟩ := semiprime_of_rough_composite hr2 hc (rough_cube hrp hrough)
  exact mem_filter.mpr ⟨hi,r.minFac,b,Nat.minFac_prime (by omega),hb,hle,hrough,he⟩

end OMA.R_mse_1838931_R2_H2_R1
