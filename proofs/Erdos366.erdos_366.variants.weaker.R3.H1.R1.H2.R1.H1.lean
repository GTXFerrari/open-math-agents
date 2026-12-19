import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1
import Mathlib

/-! With `N = x ^ 3 > 1` and `y ^ 3` a unit modulo `N`, `b` is the canonical representative of
its inverse, so `b * y ^ 3 ≡ 1 (mod N)`, i.e. `b * y ^ 3 = a * N + 1` with `a = b * y ^ 3 / N`.
Then `b ≠ 0` (else `0 ≡ 1`), and `a ≠ 0` since `b * y ^ 3 ≥ y ^ 3 ≥ 8`. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1.H1 := by
  intro x y hx hy hc
  let b := (((y^3 : ℕ) : ZMod (x^3))⁻¹).val
  have h := congrArg ZMod.val (ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow 3 3 hc.symm))
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (Nat.one_lt_pow (by decide) hx), mul_comm] at h
  have hb : 0 < b := by
    change (b*y^3) % x^3 = 1 at h
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  have e := Nat.div_add_mod (b*y^3) (x^3)
  rw [h, mul_comm] at e
  refine ⟨?_, hb, e⟩
  have gt := (Nat.one_lt_pow (by decide : 3 ≠ 0) hy).trans_le (Nat.le_mul_of_pos_left (y^3) hb)
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at e
  omega
