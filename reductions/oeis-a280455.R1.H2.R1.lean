import OMAReductions.R_oeis_a280455_R1
import Mathlib

-- Reduction oeis-a280455.R1.H2.R1 of step oeis-a280455.R1.H2
-- Credit: @GTXFerrari

/-!
# Separating the arithmetic and angular conditions for A280455

For a partition shift p(z), write m = n - p(z). Completing squares
gives u = 3(x+y), v = |3(x-y)-1| and 12m+1 = u²+v². The inverse map
needs v ≤ u+1. The extra one is necessary when x = 0.

H1 asks only for a shift satisfying the two-square criterion. H2 only
has to improve a positive excess v-u > 1, possibly at a different shift.
The new pair may still lie outside the required sector. Minimize the
excess over all shifts to finish.

We discharge the improvement unconditionally if the norm has a proper
divisor admitting two representations, one on each side of the diagonal
when the multiple of three is in the second coordinate. For example,
85 = 7²+6² = 2²+9² works. Cancel the divisor using valuations, then select
the representation that makes the dot product dominate the determinant.
-/

namespace OMA.R_oeis_a280455_R1_H2_R1

/-- Find a shift avoiding all the local obstructions for two squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    ∃ z : ℕ, 0 < z ∧ Fintype.card (Nat.Partition z) ≤ n ∧
      let w := 12 * (n - Fintype.card (Nat.Partition z)) + 1
      ∀ q ∈ w.primeFactors, q % 4 = 3 → Even (padicValNat q w)

/-- Improve a pair outside the sector when no proper divisor supplies
both orientations. This allows a change of the partition index. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n → ∀ z u v : ℕ, 0 < z →
    Fintype.card (Nat.Partition z) ≤ n →
    12 * (n - Fintype.card (Nat.Partition z)) + 1 = u^2 + v^2 →
    3 ∣ u → u+1 < v →
    (∀ a b c d : ℕ, 3 ∣ b → 3 ∣ d → b ≤ a → c ≤ d →
      a^2 + b^2 = c^2 + d^2 → a^2 + b^2 < u^2 + v^2 →
      ¬ (a^2 + b^2 ∣ u^2 + v^2)) →
    ∃ z' u' v' : ℕ, 0 < z' ∧ Fintype.card (Nat.Partition z') ≤ n ∧
      12 * (n - Fintype.card (Nat.Partition z')) + 1 = u'^2 + v'^2 ∧
      3 ∣ u' ∧ v' - u' < v - u

lemma minus_twice (x : ℕ) :
    (2 : ℤ) * (↑(x * (3*x-1) / 2 : ℕ) : ℤ) = 3 * (x : ℤ)^2 - x := by
  rcases x with _|x
  · norm_num
  rw [show 3 * (x+1) - 1 = 3*x+2 by omega]
  have hd : 2 ∣ (x+1) * (3*x+2) := by
    rcases Nat.even_or_odd x with ⟨k,h⟩|⟨k,h⟩
    · exact dvd_mul_of_dvd_right (by omega) _
    · exact dvd_mul_of_dvd_left (by omega) _
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  push_cast
  ring

lemma plus_twice (y : ℕ) :
    (2 : ℤ) * (↑(y * (3*y+1) / 2 : ℕ) : ℤ) = 3 * (y : ℤ)^2 + y := by
  have hd : 2 ∣ y * (3*y+1) := by
    rcases Nat.even_or_odd y with ⟨k,h⟩|⟨k,h⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  push_cast
  ring

lemma sector_forward {m x y : ℕ}
    (he : m = x * (3*x-1) / 2 + y * (3*y+1) / 2) :
    ∃ u v : ℕ, 12*m+1 = u^2+v^2 ∧ 3 ∣ u ∧ v ≤ u+1 := by
  refine ⟨3*(x+y), (3*((x:ℤ)-y)-1).natAbs, ?_, dvd_mul_right _ _, by omega⟩
  apply Nat.cast_injective (R := ℤ)
  rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_pow,
      Nat.cast_pow, Int.natAbs_sq]
  push_cast only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linarith [minus_twice x, plus_twice y]

lemma parity_square (n : ℕ) : n^2 % 2 = n % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h]

lemma pent_sector (m : ℕ) :
    (∃ x y : ℕ, m = x * (3*x-1) / 2 + y * (3*y+1) / 2) ↔
    ∃ u v : ℕ, 12*m+1 = u^2+v^2 ∧ 3 ∣ u ∧ v ≤ u+1 := by
  constructor
  · rintro ⟨x,y,h⟩
    exact sector_forward h
  rintro ⟨u,v,he,hu,hv⟩
  have h3 : ¬3 ∣ v := by
    intro h
    have hw : 3 ∣ 12*m+1 := he.symm ▸ dvd_add (dvd_pow hu (by decide)) (dvd_pow h (by decide))
    omega
  have hp : u % 2 + v % 2 = 1 := by
    have ht := congrArg (· % 2) he
    rw [Nat.add_mod (u^2) (v^2), parity_square, parity_square] at ht
    omega
  obtain ⟨w,hw,hw3,hwlo,hwhi,hwp⟩ : ∃ w : ℤ, (v:ℤ)^2 = w^2 ∧ 3 ∣ w+1 ∧
      -(u:ℤ) ≤ w+1 ∧ w+1 ≤ (u:ℤ) ∧ 2 ∣ (u:ℤ)+w+1 := by
    by_cases h : v % 3 = 2
    · exact ⟨v,rfl,by omega,by omega,by omega,by omega⟩
    · exact ⟨-(v:ℤ),by ring,by omega,by omega,by omega,by omega⟩
  let x := (((u : ℤ)+w+1)/6).toNat
  let y := (((u : ℤ)-w-1)/6).toNat
  have hx : 6*(x:ℤ) = (u:ℤ)+w+1 := by dsimp [x]; omega
  have hy : 6*(y:ℤ) = (u:ℤ)-w-1 := by dsimp [y]; omega
  have hu' : (u : ℤ) = 3*((x:ℤ)+y) := by omega
  have hw' : w = 3*((x:ℤ)-y)-1 := by omega
  have hi : (12:ℤ)*m+1 = (u:ℤ)^2+(v:ℤ)^2 := by exact_mod_cast he
  rw [hw,hu',hw'] at hi
  refine ⟨x,y,?_⟩
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add]
  linarith [minus_twice x, plus_twice y]

lemma mod_three_square (k : ℕ) : k^2 % 3 = if 3 ∣ k then 0 else 1 := by
  rw [Nat.pow_mod]
  have hm := Nat.mod_lt k (by decide : 0 < 3)
  interval_cases h : k % 3
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega)]

lemma orient {w : ℕ} (hw : w % 3 = 1) (hn : ∃ u v : ℕ, w = u^2+v^2) :
    ∃ u v : ℕ, w = u^2+v^2 ∧ 3 ∣ u := by
  obtain ⟨u,v,h⟩ := hn
  by_cases hu : 3 ∣ u
  · exact ⟨u,v,h,hu⟩
  refine ⟨v,u,by rw [add_comm]; exact h,?_⟩
  by_contra hv
  rw [h, Nat.add_mod, mod_three_square, mod_three_square, if_neg hu, if_neg hv] at hw
  contradiction

lemma cancel_norm {d t : ℕ} (ht : d*t ≠ 0)
    (hdt : ∃ a b : ℕ, d*t = a^2+b^2) (hd : ∃ a b : ℕ, d = a^2+b^2) :
    ∃ r s : ℕ, t = r^2+s^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hq3
  have hq0 := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hq0⟩
  have h1 := Nat.eq_sq_add_sq_iff.mp hdt q
    (Nat.primeFactors_mono (dvd_mul_left t d) ht hq) hq3
  have hd0 : d ≠ 0 := left_ne_zero_of_mul ht
  have ht0 : t ≠ 0 := right_ne_zero_of_mul ht
  rw [padicValNat.mul hd0 ht0, Nat.even_add] at h1
  apply h1.mp
  by_cases h : q ∣ d
  · exact Nat.eq_sq_add_sq_iff.mp hd q (Nat.mem_primeFactors.mpr ⟨hq0,h,hd0⟩) hq3
  · rw [padicValNat.eq_zero_of_not_dvd h]
    exact ⟨0,rfl⟩

/-- Multiply two oriented norms whose larger coordinates match.
The new multiple of three is the dot product and dominates the determinant. -/
lemma dot_dominates (a b r s : ℕ) (hb : 3 ∣ b) (hr : 3 ∣ r)
    (hm : (b ≤ a ∧ s ≤ r) ∨ (a ≤ b ∧ r ≤ s)) :
    ∃ u v : ℕ, (a^2+b^2)*(r^2+s^2) = u^2+v^2 ∧ 3 ∣ u ∧ v ≤ u := by
  have h1 : b*r ≤ a*r+b*s := by
    rcases hm with ⟨h,_⟩|⟨_,h⟩
    · exact Nat.le_add_right_of_le (Nat.mul_le_mul_right r h)
    · exact Nat.le_add_left_of_le (Nat.mul_le_mul_left b h)
  have h2 : a*s ≤ a*r+b*s := by
    rcases hm with ⟨_,h⟩|⟨h,_⟩
    · exact Nat.le_add_right_of_le (Nat.mul_le_mul_left a h)
    · exact Nat.le_add_left_of_le (Nat.mul_le_mul_right s h)
  refine ⟨a*r+b*s, ((a*s:ℕ) - ((b*r:ℕ):ℤ)).natAbs, ?_,
    dvd_add (dvd_mul_of_dvd_right hr a) (dvd_mul_of_dvd_left hb s), by omega⟩
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [sq_abs]
  ring

/-- A factor with representations on both sides of the diagonal fixes
the orientation for every representable cofactor. -/
lemma rotate_factor {w a b c d : ℕ} (hw : w % 3 = 1)
    (hn : ∃ r s : ℕ, w = r^2+s^2)
    (hb : 3 ∣ b) (hd : 3 ∣ d) (hba : b ≤ a) (hcd : c ≤ d)
    (hrep : a^2+b^2 = c^2+d^2) (hf : a^2+b^2 ∣ w) :
    ∃ u v : ℕ, w = u^2+v^2 ∧ 3 ∣ u ∧ v ≤ u := by
  obtain ⟨t,rfl⟩ := hf
  have hmod : t % 3 = 1 := by
    rw [Nat.mul_mod, Nat.add_mod, mod_three_square, mod_three_square, if_pos hb] at hw
    split at hw
    · simp at hw
    · simpa using hw
  obtain ⟨r,s,hrs,hr⟩ := orient hmod (cancel_norm (by omega) hn ⟨a,b,rfl⟩)
  rw [hrs]
  rcases le_total s r with h|h
  · exact dot_dominates a b r s hb hr (.inl ⟨hba,h⟩)
  · rw [hrep]
    exact dot_dominates c d r s hd hr (.inr ⟨hcd,h⟩)

theorem main : H1 → H2 → OMA.R_oeis_a280455_R1.H2 := by
  classical
  intro h1 h2 n _ hn
  let P := fun z => Fintype.card (Nat.Partition z)
  let gap : ℕ → Prop := fun g => ∃ z u v : ℕ, 0 < z ∧ P z ≤ n ∧
    12 * (n - P z) + 1 = u^2 + v^2 ∧ 3 ∣ u ∧ v - u = g
  have hex : ∃ g, gap g := by
    obtain ⟨z,hz,hp,hq⟩ := h1 n hn
    obtain ⟨u,v,he,hu⟩ := orient (w := 12 * (n - P z) + 1) (by omega)
      (Nat.eq_sq_add_sq_iff.mpr hq)
    exact ⟨v-u,z,u,v,hz,hp,he,hu,rfl⟩
  obtain ⟨z,u,v,hz,hp,he,hu,hgap⟩ := Nat.find_spec hex
  have done : (∃ a b : ℕ, 12 * (n - P z) + 1 = a^2 + b^2 ∧ 3 ∣ a ∧ b ≤ a+1) →
      ∃ x y t : ℕ, 0 < t ∧ n = x * (3*x-1) / 2 + y * (3*y+1) / 2 + P t := by
    intro h
    obtain ⟨x,y,hxy⟩ := (pent_sector (n - P z)).mpr h
    exact ⟨x,y,z,hz,by omega⟩
  by_cases hv : v ≤ u+1
  · exact done ⟨u,v,he,hu,hv⟩
  by_cases hfix : ∃ a b c d : ℕ, 3 ∣ b ∧ 3 ∣ d ∧ b ≤ a ∧ c ≤ d ∧
      a^2+b^2 = c^2+d^2 ∧ a^2+b^2 < u^2+v^2 ∧ a^2+b^2 ∣ u^2+v^2
  · obtain ⟨a,b,c,d,hb,hd,hba,hcd,hab,_,hf⟩ := hfix
    obtain ⟨i,j,hij,hi,hj⟩ := rotate_factor (w := u^2+v^2) (by omega)
      ⟨u,v,rfl⟩ hb hd hba hcd hab hf
    exact done ⟨i,j,he.trans hij,hi,by omega⟩
  have hbad := h2 n hn z u v hz hp he hu (by omega)
    (fun a b c d hb hd ha hc heq hlt hdvd => hfix ⟨a,b,c,d,hb,hd,ha,hc,heq,hlt,hdvd⟩)
  obtain ⟨t,i,j,ht,hpt,hij,hi,hlt⟩ := hbad
  exact (Nat.find_min hex (show j-i < Nat.find hex by omega)
    ⟨t,i,j,ht,hpt,hij,hi,rfl⟩).elim

end OMA.R_oeis_a280455_R1_H2_R1
