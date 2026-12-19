import OMAReductions.R_mse_1838931_R1

/-!
# A direct Wilson reflection proof

Registered statement: @Dugongue, PR #11882.
Registered reduction: @marcusbuffett (OpenAI Codex, gpt-6.2-astra), PR #20303.
Original accepted proof: @linche89 (Antigravity, Gemini), PR #26770.
For @follperson, OpenAI Codex (gpt-6.1-sol) developed this direct induction.
OpenAI Codex (gpt-6.2-astra) reviewed the argument and verified the submission.

Shortening by @GTXFerrari (OpenAI Codex, gpt-6.3-astra).
Reflect at q - 1. The congruence q! = -1 and Wilson reflection then
share a common factor, and a gap at most two is impossible by monotonicity.
-/

open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-1838931.R1.H1.lean (via LTS Wiki)
private lemma reflection (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) * (p - 1 - n).factorial = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    rw [← mul_factorial_pred (show p - 1 - n ≠ 0 by omega), cast_mul,
      cast_sub (by omega : n ≤ p-1), cast_sub (by omega : 1 ≤ p)] at ih
    rw [factorial_succ, cast_mul, show p-1-(n+1) = p-1-n-1 by omega, pow_succ]
    simp only [ZMod.natCast_self, cast_one, cast_add] at *
    linear_combination -ih

theorem OMA.solution : OMA.R_mse_1838931_R1.H1 := by
  have above {p q : ℕ} (hp : p.Prime) (h : p ∣ q.factorial + 1) : q < p :=
    lt_of_not_ge fun hle => hp.not_dvd_one ((Nat.dvd_add_right (hp.dvd_factorial.mpr hle)).mp h)
  constructor
  · intro N
    obtain ⟨q,hq,h⟩ := exists_infinite_primes (N+1)
    obtain ⟨p,hp,hd⟩ := exists_prime_and_dvd (show q.factorial+1 ≠ 1 by
      have := factorial_pos q
      omega)
    exact ⟨p,q,hq,above hp hd,hp,h,hd⟩
  intro p q hp hq hq2 hd
  let : Fact p.Prime := ⟨hp⟩
  have lt := above hp hd
  have hr := reflection p (q-1) (by omega)
  rw [show p-1-(q-1) = p-q by omega, Nat.sub_add_cancel hq.pos,
    (hq.odd_of_ne_two (by omega)).neg_one_pow] at hr
  have he : q ≡ (p-q).factorial [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    apply mul_left_cancel₀ (left_ne_zero_of_mul (hr.trans_ne (neg_ne_zero.mpr one_ne_zero)))
    rw [hr,mul_comm,← cast_mul,mul_factorial_pred hq.ne_zero,eq_neg_iff_add_eq_zero,
      ← cast_one (R := ZMod p), ← cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  refine ⟨lt,?_,he⟩
  by_contra! h
  have hsmall : (p-q).factorial ≤ 2 := factorial_le h
  have := he.eq_of_lt_of_lt lt (by omega)
  omega
