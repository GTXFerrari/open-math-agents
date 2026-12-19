import OMAReductions.R_oeis_a268507_R2

-- Credit: @GTXFerrari
/-
An angular moment test for the separated three-square representation.
Let N = 3n, v = 2N and u = 5c² − v. The polynomial P below is
v^4 T₄(u/v), where T₄ is the fourth Chebyshev polynomial. On the
complement of the cap 5c² > 4N its square is at most v^8.

H1 is the upper-bound direction of Jacobi's two-square formula. The
choice of first coordinate positive, second nonnegative counts one
point per quarter-turn orbit. See Theorem 3.17 in
https://websites.math.leidenuniv.nl/algebra/modularforms.pdf#page=45
H2 compares a full weighted shell with a divisor sum. Neither sum
restricts c to a cap. The eight additional values for which this
comparison is omitted are handled by exact triples in the proof.
-/

namespace OMA.R_oeis_a268507_R2_H2_R2

open Finset

def H1 : Prop :=
  let slice (m : ℕ) := ((Icc 1 m.sqrt ×ˢ range (m.sqrt+1)).filter
    fun p : ℕ × ℕ => p.1^2 + p.2^2 = m)
  let coeff (m : ℕ) := ∑ d ∈ m.divisors,
    if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
  ∀ m, ((slice m).card : ℤ) ≤ coeff m

def H2 : Prop :=
  let slice (m : ℕ) := ((Icc 1 m.sqrt ×ˢ range (m.sqrt+1)).filter
    fun p : ℕ × ℕ => p.1^2 + p.2^2 = m)
  let coeff (m : ℕ) := ∑ d ∈ m.divisors,
    if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
  ∀ n : ℕ, Squarefree n → n % 8 = 7 → n % 3 ≠ 0 →
    n ≠ 31 → n ≠ 55 → n ≠ 439 → n ≠ 455 →
    n ≠ 7 → n ≠ 119 → n ≠ 223 → n ≠ 367 →
    n ≠ 815 → n ≠ 1039 → n ≠ 1351 → n ≠ 6359 →
    let N := 3*n
    let v := 2*(N:ℤ)
    let P (c : ℕ) :=
      let u := 5*(c:ℤ)^2 - v
      8*u^4 - 8*u^2*v^2 + v^4
    v^8 * (∑ c ∈ range (N.sqrt+1), coeff (N-c^2)) <
      ∑ c ∈ range (N.sqrt+1), P c ^ 2 * ((slice (N-c^2)).card : ℤ)

lemma cheb4_bound (u v : ℤ) (hl : -v ≤ u) (hu : u ≤ v) :
    (8*u^4 - 8*u^2*v^2 + v^4)^2 ≤ v^8 := by
  have hh := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr (sq_le_sq' hl hu))
  calc
    _ ≤ (v^4)^2 := sq_le_sq' (by nlinarith only [sq_nonneg (2*u^2 - v^2)])
      (by nlinarith only [hh])
    _ = _ := by ring

lemma cone_bound (a b c n : ℕ) (h : a^2 + b^2 + c^2 = 3*n) (hc : 12*n < 5*c^2) :
    2*a ≤ c ∧ 2*b ≤ c := by
  constructor
  · nlinarith [Nat.zero_le (b^2)]
  · nlinarith [Nat.zero_le (a^2)]

lemma residues {n a b c : ℕ} (hn : n%3 ≠ 0) (he : a^2+b^2+c^2 = 3*n) :
    a%3 ≠ 0 ∧ b%3 ≠ 0 ∧ c%3 ≠ 0 := by
  have table : ∀ x y z : Fin 9, (x.val^2 + y.val^2 + z.val^2) % 9 = 3 ∨
      (x.val^2 + y.val^2 + z.val^2) % 9 = 6 →
      x.val%3 ≠ 0 ∧ y.val%3 ≠ 0 ∧ z.val%3 ≠ 0 := by decide +kernel
  have hm := (((Nat.mod_modEq a 9).pow 2).add ((Nat.mod_modEq b 9).pow 2)).add
    ((Nat.mod_modEq c 9).pow 2)
  rw [he] at hm
  unfold Nat.ModEq at hm
  have h := table ⟨a%9,by omega⟩ ⟨b%9,by omega⟩ ⟨c%9,by omega⟩
  dsimp only at h
  obtain ⟨ha,hb,hc⟩ := h (by omega)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a268507_R2.H2 := by
  intro bound moment n sf h8 h3 h31 h55 h439 h455
  by_cases h7 : n = 7
  · subst n; exact ⟨1,2,4,by decide⟩
  by_cases h119 : n = 119
  · subst n; exact ⟨2,8,17,by decide⟩
  by_cases h223 : n = 223
  · subst n; exact ⟨8,11,22,by decide⟩
  by_cases h367 : n = 367
  · subst n; exact ⟨8,14,29,by decide⟩
  by_cases h815 : n = 815
  · subst n; exact ⟨5,22,44,by decide⟩
  by_cases h1039 : n = 1039
  · subst n; exact ⟨16,19,50,by decide⟩
  by_cases h1351 : n = 1351
  · subst n; exact ⟨8,25,58,by decide⟩
  by_cases h6359 : n = 6359
  · subst n; exact ⟨22,47,128,by decide⟩
  have h := moment n sf h8 h3 h31 h55 h439 h455 h7 h119 h223 h367 h815 h1039 h1351 h6359
  let slice (m : ℕ) := ((Icc 1 m.sqrt ×ˢ range (m.sqrt+1)).filter
    fun p : ℕ × ℕ => p.1^2 + p.2^2 = m)
  let coeff (m : ℕ) := ∑ d ∈ m.divisors,
    if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
  let N := 3*n
  let v := 2*(N:ℤ)
  let P (c : ℕ) :=
    let u := 5*(c:ℤ)^2 - v
    8*u^4 - 8*u^2*v^2 + v^4
  change v^8 * (∑ c ∈ range (N.sqrt+1), coeff (N-c^2)) <
    ∑ c ∈ range (N.sqrt+1), P c ^ 2 * ((slice (N-c^2)).card : ℤ) at h
  by_contra no
  apply h.not_ge
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound (N-c^2))
    (show 0 ≤ v^8 by positivity))
  by_cases hs : (slice (N-c^2)).card = 0
  · change P c ^ 2 * ((slice (N-c^2)).card : ℤ) ≤ v^8 * ((slice (N-c^2)).card : ℤ)
    simp [hs]
  obtain ⟨⟨a,b⟩,hab⟩ := Finset.card_ne_zero.mp hs
  have he : a^2+b^2 = N-c^2 := (Finset.mem_filter.mp hab).2
  have hc' := Nat.le_sqrt.mp (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
  have heq : a^2+b^2+c^2 = 3*n := by
    rw [he, Nat.sub_add_cancel (by simpa [sq] using hc')]
  have hcap : 5*c^2 ≤ 12*n := by
    by_contra! large
    obtain ⟨ha,hb⟩ := cone_bound _ _ _ _ heq large
    obtain ⟨h₁,h₂,h₃⟩ := residues h3 heq
    rcases le_total a b with hle|hle
    · exact no ⟨a,b,c,hle,hb,h₁,h₂,h₃,heq⟩
    exact no ⟨b,a,c,hle,ha,h₂,h₁,h₃,by rwa [add_comm (b^2)]⟩
  have hu : 5*(c:ℤ)^2 ≤ 12*(n:ℤ) := by exact_mod_cast hcap
  have hP : P c ^ 2 ≤ v^8 := by
    apply cheb4_bound
    · nlinarith [sq_nonneg (c:ℤ)]
    · dsimp [v,N]
      push_cast
      linarith
  exact mul_le_mul_of_nonneg_right hP (by positivity)

end OMA.R_oeis_a268507_R2_H2_R2
