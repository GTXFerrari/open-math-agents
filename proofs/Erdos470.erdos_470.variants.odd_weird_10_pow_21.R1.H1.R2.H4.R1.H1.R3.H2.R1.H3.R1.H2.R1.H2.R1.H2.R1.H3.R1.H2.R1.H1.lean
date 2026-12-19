import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-
# Two branches of the odd weird number bound

@GTXFerrari (OpenAI Codex, gpt-6.3-astra)
Fang, arXiv 2207.12906, Theorem 1.1. Here the exponent of 3 is four
and the eight primes beyond 5 start at 13 or higher. We construct
divisor subsets for the excess, using the size bound to control gaps
between successive prime factors.
-/

namespace OMA.OddWeird405

open Finset

def Hit (n k : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, x ∣ n) ∧ ∑ x ∈ s, x = k

lemma Hit.lift {m n k : ℕ} (h : Hit m k) (hd : m ∣ n) : Hit n k := by
  obtain ⟨s, hs, e⟩ := h
  exact ⟨s, fun x hx => (hs x hx).trans hd, e⟩

lemma join {m n p a b : ℕ} (hp : 0 < p) (hm : m ∣ p*n) (h : ¬ p ∣ m)
    (ha : Hit m a) (hb : Hit n b) : Hit (p*n) (a + p*b) := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have hd : Disjoint s (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    exact h ((dvd_mul_right p y).trans (hs _ hx))
  refine ⟨s ∪ t.image (p * ·), ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with h'|h'
    · exact (hs _ h').trans hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h'
    exact Nat.mul_dvd_mul_left _ (ht _ hy)
  rw [sum_union hd, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
    Finset.mul_sum]

/-- Bit k records whether k can be made using each entry at most once. -/
def mask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := mask ds; m ||| (m <<< d)

lemma mask_sound {n k : ℕ} {ds : List ℕ} (nd : ds.Nodup)
    (hd : ∀ x ∈ ds, x ∣ n) (hk : (mask ds).testBit k = true) : Hit n k := by
  suffices ∃ t : Finset ℕ, (∀ x ∈ t, x ∈ ds) ∧ ∑ x ∈ t, x = k by
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨t, fun x hx => hd x (ht x hx), rfl⟩
  clear hd
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by
      change Nat.testBit (2^0) k = true at hk
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
      exact hk.symm
    exact ⟨∅, by simp, by simp [this]⟩
  | cons d ds ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp nd
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with h | ⟨hle, h⟩
    · obtain ⟨t, hmem, he⟩ := ih ht h
      exact ⟨t, fun x hx => List.mem_cons_of_mem _ (hmem x hx), he⟩
    obtain ⟨t, hmem, he⟩ := ih ht h
    refine ⟨insert d t, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp
      · exact List.mem_cons_of_mem _ (hmem x hx)
    rw [sum_insert (fun hx => hf (hmem d hx)), he, Nat.add_sub_of_le hle]

def digits405 : List ℕ := [1,3,5,9,15,27,45,81,135]
def digits2025 : List ℕ := [1,3,5,9,15,25,27,45,75,81,135,225,405,675]

lemma base405 (k : ℕ) (h : k ≤ 107) : Hit 405 (3*k) := by
  have hc : ∀ i : Fin 108, (mask digits405).testBit (3*i.val) = true := by decide +kernel
  exact mask_sound (ds := digits405) (by decide +kernel) (by decide +kernel) (hc ⟨k,by omega⟩)

lemma base2025 (k : ℕ) (hu : k ≤ 1703) (h : k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 11 ∧ k ≠ 22) :
    Hit 2025 k := by
  apply mask_sound (ds := digits2025) (by decide +kernel) (by decide +kernel)
  by_cases hs : k < 23
  · have hc : ∀ i : Fin 23, i.val ≠ 2 → i.val ≠ 7 → i.val ≠ 11 → i.val ≠ 22 →
        (mask digits2025).testBit i.val = true := by decide +kernel
    exact hc ⟨k,hs⟩ h.1 h.2.1 h.2.2.1 h.2.2.2
  have hc : (mask digits2025 >>> 23) % 2^1681 = 2^1681-1 := by decide +kernel
  have ht := congrArg (fun x : ℕ => x.testBit (k-23)) hc
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show k-23 < 1681 by omega), Bool.true_and, Nat.add_sub_of_le (by omega : 23 ≤ k)] using ht

/-- From l onward all indices are realized. Below l, at most one
consecutive index can be missing. -/
def Cover (n d l u : ℕ) : Prop :=
  ∀ k ≤ u, ∃ b, b ≤ k ∧ k ≤ b+1 ∧ (l ≤ k → b = k) ∧ Hit n (d*b)

lemma Cover.hit {n d l u k : ℕ} (h : Cover n d l u) (h₁ : l ≤ k) (h₂ : k ≤ u) :
    Hit n (d*k) := by
  obtain ⟨b, _, _, he, hb⟩ := h k h₂
  rwa [← he h₁]

lemma five (t k : ℕ) (hu : k ≤ 1703 * 5^t) (h : k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 11 ∧ k ≠ 22) :
    Hit (2025 * 5^t) k := by
  induction t generalizing k with
  | zero => simpa using base2025 k (by simpa using hu) h
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc] at hu ⊢
    by_cases hl : k ≤ 1703 * 5^t
    · exact (ih _ hl h).lift (dvd_mul_right _ _)
    have ha : ∃ a, a ≤ 27 ∧ Hit 81 a ∧ a % 5 = k % 5 := by
      have aux : ∀ i : Fin 5, ∃ a : Fin 28, (a.val = 0 ∨ a.val ∣ 81) ∧ a.val % 5 = i.val :=
        by decide +kernel
      obtain ⟨⟨a,ha⟩, h₁, h₂⟩ := aux ⟨k%5, by omega⟩
      refine ⟨a, by omega, ?_, h₂⟩
      rcases h₁ with he | hd
      · exact ⟨∅, by simp, by simpa using he.symm⟩
      · exact ⟨{a}, by simpa using hd, by simp⟩
    obtain ⟨a,ha,hs,he⟩ := ha
    have ht : 0 < 5^t := by positivity
    have hq := ih (k/5 - a/5) (by omega) (by omega)
    have hj := join (by decide : 0 < 5)
      (show 81 ∣ 5 * (2025 * 5^t) from dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (by decide : 81 ∣ 2025) _) _) (by decide) hs hq
    rw [Nat.mul_comm _ 5, show k = a + 5 * (k/5-a/5) by omega]
    exact hj

lemma first5 (t : ℕ) : Cover (2025 * 5^t) 1 23 (1703 * 5^t) := by
  intro k hk
  by_cases h : k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 11 ∧ k ≠ 22
  · exact ⟨k, le_rfl, by omega, fun _ => rfl, by simpa using five t k hk h⟩
  exact ⟨k-1, by omega, by omega, by omega, by
    simpa using five t (k-1) (by omega) (by omega)⟩

lemma Cover.extend {m d l u p : ℕ} (h : Cover m d l u)
    (hp : 0 < p) (hn : ¬ p ∣ m) (room : l+p ≤ u+1) (room' : 0 < l → l+2*p ≤ u+1)
    (e : ℕ) : Cover (m*p^e) d l (u*p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (m * p^e) p]
    have hd : m ∣ p * (m*p^e) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    intro k hk
    by_cases hs : k ≤ u
    · obtain ⟨b,hb,hb',hb'',hbh⟩ := h _ hs
      exact ⟨b,hb,hb',hb'',hbh.lift hd⟩
    let q := (k-l)/p
    have hq : q ≤ u*p^e := Nat.div_le_of_le_mul (by rw [mul_comm p]; omega)
    obtain ⟨b,hb,hb',hb'',hbh⟩ := ih _ hq
    have hlow : p*b ≤ k-l := (Nat.mul_le_mul_left _ hb).trans (Nat.mul_div_le _ _)
    have hhigh : k-l < p*(q+1) := Nat.lt_mul_div_succ _ hp
    have ha : k-p*b ≤ u := by
      by_cases he : b = q
      · rw [← he, mul_add, mul_one] at hhigh
        omega
      have hl : 0 < l := by by_contra! h0; exact he (hb'' (by omega))
      have hv := Nat.mul_le_mul_left p (show q+1 ≤ b+2 by omega)
      rw [mul_add p b] at hv
      specialize room' hl
      omega
    have ht := h.hit (show l ≤ k-p*b by omega) ha
    refine ⟨k, le_rfl, by omega, fun _ => rfl, ?_⟩
    have he : d*k = d*(k-p*b) + p*(d*b) := by
      rw [mul_left_comm p d, ← mul_add, Nat.sub_add_cancel (by omega)]
    rw [he]
    exact join hp hd hn ht hbh

abbrev Slot := ℕ × ℕ

def mass (xs : List Slot) := (xs.map fun x => x.1 ^ x.2).prod

@[simp] lemma mass_nil : mass [] = 1 := rfl

@[simp] lemma mass_cons (x : Slot) (xs : List Slot) :
    mass (x::xs) = x.1 ^ x.2 * mass xs := rfl

def Valid (xs : List Slot) : Prop :=
  (∀ x ∈ xs, x.1.Prime ∧ 13 ≤ x.1 ∧ 0 < x.2) ∧ xs.Pairwise (fun x y => x.1 < y.1)

lemma Valid.tail {x : Slot} {xs : List Slot} (h : Valid (x::xs)) : Valid xs :=
  ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy), (List.pairwise_cons.mp h.2).2⟩

lemma Valid.head {x : Slot} {xs : List Slot} (h : Valid (x::xs)) :
    x.1.Prime ∧ 13 ≤ x.1 ∧ 0 < x.2 ∧ ∀ y ∈ xs, x.1 < y.1 :=
  ⟨(h.1 _ (by simp)).1, (h.1 _ (by simp)).2.1, (h.1 _ (by simp)).2.2,
    (List.pairwise_cons.mp h.2).1⟩

lemma Valid.lower {xs : List Slot} (h : Valid xs) (p : ℕ) (hs : ∀ x ∈ xs, p ≤ x.1) :
    p^xs.length ≤ mass xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, pow_succ', mass_cons]
    exact Nat.mul_le_mul ((hs x (by simp)).trans (Nat.le_self_pow (by have := h.head.2.2.1; omega) _))
      (ih h.tail (fun y hy => hs y (List.mem_cons_of_mem _ hy)))

lemma Valid.pos {xs : List Slot} (h : Valid xs) : 0 < mass xs :=
  lt_of_lt_of_le (by positivity : 0 < 13^xs.length) (h.lower 13 fun x hx => (h.1 _ hx).2.1)

lemma Valid.after {x : Slot} {xs : List Slot} (h : Valid (x::xs)) {m : ℕ}
    (hm : ∀ y ∈ x::xs, ¬ y.1 ∣ m) : ∀ y ∈ xs, ¬ y.1 ∣ m * x.1^x.2 := by
  intro y hy hd
  have hp := (h.tail.1 y hy).1
  rcases hp.dvd_mul.mp hd with he|he
  · exact hm y (List.mem_cons_of_mem _ hy) he
  exact Nat.not_dvd_of_pos_of_lt h.head.1.pos (h.head.2.2.2 y hy) (hp.dvd_of_dvd_pow he)

lemma Valid.power {x : Slot} {xs : List Slot} (h : Valid (x::xs)) :
    x.1 ≤ x.1^x.2 := Nat.le_self_pow h.head.2.2.1.ne' _

/-- Once the first prime has been included, any later gap too wide for
the subset sums would already make the number larger than the cutoff. -/
lemma next_bound {x : Slot} {xs : List Slot} {K : ℕ} (v : Valid (x::xs))
    (hk : 13 ≤ K) (hb : 13*17^7 ≤ K*17^(x::xs).length)
    (hs : 405*K * mass (x::xs) < 10^21) : x.1 ≤ 107*K := by
  by_contra! big
  have hq : 17^2 ≤ x.1 := by omega
  have hrest := v.tail.lower (17^2) fun y hy => hq.trans (v.head.2.2.2 y hy).le
  have hpre : 13*17^6 ≤ K*17^xs.length := by
    rw [List.length_cons, pow_succ 17 xs.length, ← mul_assoc K] at hb
    omega
  have hsq := Nat.pow_le_pow_left hpre 2
  have hmul := Nat.mul_le_mul_left (405*K) (Nat.mul_le_mul
    (big.le.trans v.power) hrest)
  have he : 405*K*(107*K*(17^2)^xs.length) =
      405*107*(K*17^xs.length)^2 := by
    rw [← pow_mul, Nat.mul_comm 2 xs.length, pow_mul]
    ring
  rw [he] at hmul
  rw [mass_cons] at hs
  omega

lemma Cover.rest {xs : List Slot} {m d l u K : ℕ} (v : Valid xs)
    (hm : ∀ y ∈ xs, ¬ y.1 ∣ m) (hp : ∀ y ∈ xs, 17 ≤ y.1)
    (hk : 13 ≤ K) (hb : 13*17^7 ≤ K*17^xs.length) (hs : 405*K * mass xs < 10^21)
    (h : Cover m d l u) (hu : l + 107*K ≤ u) (hu' : 0 < l → l + 214*K ≤ u) :
    Cover (m * mass xs) d l (u * mass xs) := by
  induction xs generalizing m u K with
  | nil => simpa using h
  | cons x xs ih =>
    have bound := next_bound v hk hb hs
    have hx := v.head.1.pos
    have ha : 17 ≤ x.1^x.2 := (hp x (by simp)).trans v.power
    have hpow : 1 ≤ x.1^x.2 := by omega
    have step := h.extend hx (hm _ (by simp)) (by omega)
      (fun hl => by specialize hu' hl; omega) x.2
    rw [mass_cons, ← mul_assoc, ← mul_assoc]
    apply ih (K := K*x.1^x.2) v.tail (v.after hm)
      (fun y hy => hp y (List.mem_cons_of_mem _ hy)) _ _ _ step
    · have := Nat.mul_le_mul_right (x.1^x.2) hu
      rw [add_mul, mul_assoc] at this
      exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right l hpow) _) this
    · intro hl
      have := Nat.mul_le_mul_right (x.1^x.2) (hu' hl)
      rw [add_mul, mul_assoc] at this
      exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right l hpow) _) this
    · exact hk.trans (Nat.le_mul_of_pos_right _ hpow)
    · rw [List.length_cons, pow_succ' 17 xs.length, ← mul_assoc K] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K ha))
    · rwa [mass_cons, ← mul_assoc, mul_assoc 405 K] at hs

lemma Cover.eight {xs : List Slot} {m d l u : ℕ} (v : Valid xs) (hlen : xs.length = 8)
    (hm : ∀ y ∈ xs, ¬ y.1 ∣ m) (hs : 405 * mass xs < 10^21)
    (h : Cover m d l u) (hu : l + 107 ≤ u) (hu' : 0 < l → l + 214 ≤ u)
    (first : ∀ x ys, xs = x :: ys → l+x.1 ≤ u+1 ∧ (0 < l → l+2*x.1 ≤ u+1)) :
    Cover (m * mass xs) d l (u * mass xs) := by
  cases xs with
  | nil => simp at hlen
  | cons x xs =>
    obtain ⟨ha,ha'⟩ := first x xs rfl
    have hp := v.head.1.pos
    have hk := v.head.2.1.trans v.power
    have step := h.extend hp (hm _ (by simp)) ha ha' x.2
    rw [mass_cons, ← mul_assoc, ← mul_assoc]
    refine Cover.rest (K := x.1^x.2) v.tail (v.after hm) ?_ hk ?_ ?_ step ?_ ?_
    · intro y hy
      have hb := v.head.2.2.2 y hy
      have h13 := v.head.2.1
      have hpr := (v.tail.1 y hy).1
      have : ∀ k : Fin 17, 13 < k.val → ¬ k.val.Prime := by decide +kernel
      by_contra! hlt
      exact this ⟨y.1,hlt⟩ (h13.trans_lt hb) hpr
    · rw [show xs.length = 7 by simp at hlen; omega]
      exact Nat.mul_le_mul_right _ hk
    · rwa [mass_cons, ← mul_assoc] at hs
    · have := Nat.mul_le_mul_right (x.1^x.2) hu
      rw [add_mul] at this
      exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right l (by omega)) _) this
    · intro hl
      have := Nat.mul_le_mul_right (x.1^x.2) (hu' hl)
      rw [add_mul] at this
      exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right l (by omega)) _) this

def sig (n : ℕ) := ∑ i ∈ n.divisors, i

lemma sig_mul {m n : ℕ} (h : m.Coprime n) : sig (m*n) = sig m * sig n :=
  h.sum_divisors_mul

lemma sig_zero {p : ℕ} : sig (p^0) = 1 := by simp [sig]

lemma sig_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sig (p^(e+1)) = p*sig (p^e)+1 := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, sum_range_succ']
  simp only [pow_succ', Finset.mul_sum, pow_zero]

lemma Valid.cop {xs : List Slot} (h : Valid xs) {p : ℕ} (hp : p.Prime)
    (hl : ∀ x ∈ xs, p < x.1) : p.Coprime (mass xs) := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons x xs ih =>
    exact ((hp.coprime_iff_not_dvd.mpr fun hd =>
      (hl x (by simp)).ne ((Nat.prime_dvd_prime_iff_eq hp h.head.1).mp hd)).pow_right _).mul_right
      (ih h.tail fun y hy => hl y (List.mem_cons_of_mem _ hy))

lemma Valid.sig_cons {x : Slot} {xs : List Slot} (h : Valid (x::xs)) :
    sig (mass (x::xs)) = sig (x.1^x.2) * sig (mass xs) :=
  sig_mul ((h.tail.cop h.head.1 h.head.2.2.2).pow_left _)

lemma Valid.small {xs : List Slot} (h : Valid xs) {p : ℕ} (hp : p.Prime) (hl : p < 13) :
    p.Coprime (mass xs) := h.cop hp fun x hx => hl.trans_le (h.1 x hx).2.1

lemma Valid.factor {xs : List Slot} (v : Valid xs) (e : ℕ) :
    sig (81*5^e*mass xs) = 121 * sig (5^e) * sig (mass xs) := by
  rw [mul_assoc, sig_mul (show (81 : ℕ).Coprime (5^e * mass xs) from
    (((show Nat.Coprime 3 5 by decide).pow_right e).mul_right
      (v.small Nat.prime_three (by decide))).pow_left 4),
    sig_mul ((v.small Nat.prime_five (by decide)).pow_left e),
    show sig 81 = 121 by decide +kernel, mul_assoc]

lemma Valid.base_avoid {xs : List Slot} (v : Valid xs) (e : ℕ) :
    ∀ x ∈ xs, ¬ x.1 ∣ 81*5^e := by
  intro x hx hd
  obtain ⟨hp,h13,_⟩ := v.1 x hx
  rcases hp.dvd_mul.mp hd with h|h
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < x.1)
      (hp.dvd_of_dvd_pow (show x.1 ∣ 3^4 from h))
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < x.1)
      (hp.dvd_of_dvd_pow h)

lemma Valid.upper {xs : List Slot} (h : Valid xs) (hl : ∀ x ∈ xs, 108 ≤ x.1) :
    107^xs.length * sig (mass xs) ≤ 108^xs.length * mass xs := by
  induction xs with
  | nil => simp [sig]
  | cons x xs ih =>
    have hp := hl x (by simp)
    have hpp (e : ℕ) : 107 * sig (x.1^e) < 108 * x.1^e := by
      induction e with
      | zero => rw [sig_zero, pow_zero]; decide
      | succ e he =>
        rw [sig_step h.head.1, pow_succ']
        have hh := Nat.mul_le_mul_left x.1 (Nat.succ_le_of_lt he)
        rw [Nat.mul_succ, mul_left_comm x.1 107, mul_left_comm x.1 108] at hh
        omega
    rw [List.length_cons, pow_succ' 107, pow_succ' 108, h.sig_cons, mass_cons,
      mul_mul_mul_comm 107, mul_mul_mul_comm 108]
    exact Nat.mul_le_mul (hpp _).le (ih h.tail fun y hy => hl y (List.mem_cons_of_mem _ hy))

lemma Valid.first {x : Slot} {xs : List Slot} (h : Valid (x::xs))
    (hlen : (x::xs).length = 8) (ha : (405*mass (x::xs)).Abundant) : x.1 ≤ 108 := by
  by_contra! hh
  have hu := h.upper fun y hy => by
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    exact (show 108 ≤ x.1 by omega).trans (h.head.2.2.2 y hy).le
  rw [hlen] at hu
  have ha' : 2 * (81*5^1*mass (x::xs)) < sig (81*5^1*mass (x::xs)) :=
    Nat.abundant_iff_sum_divisors.mp ha
  rw [h.factor, sig_step Nat.prime_five, sig_zero] at ha'
  omega

lemma Valid.excess {xs : List Slot} (h : Valid xs) (e : ℕ)
    (hd : ∀ d ∈ (81*5^e*mass xs).properDivisors, d.Deficient) :
    60*(sig (81*5^e*mass xs) - 2*(81*5^e*mass xs)) ≤ 81*5^e*mass xs := by
  let w := 5^e*mass xs
  have hw : 0 < w := Nat.mul_pos (by positivity) h.pos
  have hc : Nat.Coprime 3 w :=
    ((show Nat.Coprime 3 5 by decide).pow_right _).mul_right (h.small Nat.prime_three (by decide))
  rw [mul_assoc] at hd ⊢
  have hd' := hd (27*w) (Nat.mem_properDivisors.mpr ⟨⟨3, by dsimp [w]; ring⟩,
    Nat.mul_lt_mul_of_pos_right (by decide : 27 < 81) hw⟩)
  have hd'' : sig (27*w) < 2*(27*w) := by
    unfold sig
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd'
    omega
  rw [sig_mul (show Nat.Coprime 27 w from hc.pow_left 3), show sig 27 = 40 by decide +kernel] at hd''
  change 60*(sig (81*w) - 2*(81*w)) ≤ 81*w
  rw [sig_mul (show Nat.Coprime 81 w from hc.pow_left 4), show sig 81 = 121 by decide +kernel]
  omega

lemma Hit.excludes {n k : ℕ} (h : Hit n k) (hk : k = sig n - 2*n)
    (hsmall : k < n) (hw : n.Weird) : False := by
  obtain ⟨s,hs,he⟩ := h
  have hsub : s ⊆ n.properDivisors := by
    intro d hd
    have hle : d ≤ ∑ i ∈ s, i := single_le_sum (fun i _ => Nat.zero_le i) hd
    exact Nat.mem_properDivisors.mpr ⟨hs d hd, by omega⟩
  apply hw.2
  refine ⟨hw.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  have ha := hw.1
  unfold Nat.Abundant at ha
  unfold sig at hk
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hk
  have := sum_sdiff hsub (f := fun i => i)
  omega

noncomputable def invSum (ds : List ℕ) : ℝ := (ds.map fun p : ℕ => (p : ℝ)⁻¹).sum

lemma nine (ds : List ℕ) (hlen : ds.length = 9) (hp : 0 < ds.prod)
    (hs : invSum ds ≤ 2/25) : 4*10^21 ≤ 2025*ds.prod := by
  let z (i : Fin ds.length) := (ds.get i : ℝ)⁻¹
  have hsum : ∑ i, z i = invSum ds := by
    have h := congrArg invSum (List.ofFn_get ds)
    simpa only [invSum, List.map_ofFn, List.sum_ofFn, Function.comp_def, z] using h
  have hprod : ∏ i, z i = (ds.prod : ℝ)⁻¹ := by
    unfold z
    rw [prod_inv_distrib, ← Nat.cast_prod, ← List.prod_ofFn, List.ofFn_get]
  have hw : ∑ _i : Fin ds.length, (1 : ℝ) = 9 := by simp [hlen]
  have hm := Real.geom_mean_le_arith_mean univ (fun _ => 1) z
    (by intros; norm_num) (by rw [hw]; norm_num) (fun i _ => by unfold z; positivity)
  simp only [Real.rpow_one, one_mul, hw, hsum, hprod] at hm
  have hd : 0 < (ds.prod : ℝ) := by exact_mod_cast hp
  have hu := hm.trans (div_le_div_of_nonneg_right hs (by norm_num))
  have hb := pow_le_pow_left₀ (by positivity) hu 9
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num), Real.rpow_one] at hb
  have ha := (inv_le_iff_one_le_mul₀ hd).mp hb
  have : (4:ℝ)*10^21 ≤ 2025*ds.prod := by linarith
  exact_mod_cast this

@[simp] lemma invSum_cons (p : ℕ) (ps : List ℕ) :
    invSum (p::ps) = (p:ℝ)⁻¹ + invSum ps := rfl

lemma invSum_nonneg (ps : List ℕ) : 0 ≤ invSum ps := by
  induction ps with
  | nil => simp [invSum]
  | cons p ps ih => rw [invSum_cons]; positivity

def bases (xs : List Slot) := xs.map Prod.fst

@[simp] lemma bases_cons (x : Slot) (xs : List Slot) :
    bases (x::xs) = x.1 :: bases xs := rfl

lemma Valid.bases_prod {xs : List Slot} (v : Valid xs) :
    0 < (bases xs).prod ∧ (bases xs).prod ≤ mass xs := by
  induction xs with
  | nil => exact ⟨by decide, le_rfl⟩
  | cons x xs ih =>
    rw [mass_cons, bases_cons, List.prod_cons]
    exact ⟨Nat.mul_pos v.head.1.pos (ih v.tail).1, Nat.mul_le_mul v.power (ih v.tail).2⟩

lemma Valid.repeated {xs : List Slot} (v : Valid xs) (hr : ∃ x ∈ xs, 2 ≤ x.2) :
    ∃ ds : List ℕ, ds.length = xs.length+1 ∧ invSum ds = invSum (bases xs) ∧
      0 < ds.prod ∧ ds.prod ≤ 4 * mass xs := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    have hp := v.head.1.pos
    obtain ⟨y,hy,he⟩ := hr
    rcases List.mem_cons.mp hy with rfl|hy
    · refine ⟨(2*y.1)::(2*y.1)::bases xs, by simp [bases], ?_, ?_, ?_⟩
      · simp only [invSum_cons, bases_cons, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
        ring
      · simp only [List.prod_cons]
        have := v.tail.bases_prod.1
        positivity
      · rw [mass_cons, List.prod_cons, List.prod_cons]
        have hh := Nat.pow_le_pow_right hp he
        convert Nat.mul_le_mul_left 4 (Nat.mul_le_mul hh v.tail.bases_prod.2) using 1
        ring
    obtain ⟨ds,hlen,hsum,hp',hu⟩ := ih v.tail ⟨y,hy,he⟩
    refine ⟨x.1 :: ds, by simp [hlen], by simp [hsum], ?_, ?_⟩
    · exact Nat.mul_pos hp hp'
    rw [List.prod_cons, mass_cons, mul_left_comm 4]
    exact Nat.mul_le_mul v.power hu

lemma sig_power_inv {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (↑(p^e : ℕ) : ℝ) * (1 + (p:ℝ)⁻¹) ≤ sig (p^e) := by
  have hl : p^e * (p+1) ≤ p * sig (p^e) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have ha : p^(a+1) + p^a ≤ sig (p^(a+1)) := by
      clear he
      induction a with
      | zero => rw [sig_step hp, sig_zero, pow_zero, pow_one, mul_one]
      | succ a ih =>
        rw [sig_step hp, pow_succ' p (a+1)]
        have hv := Nat.mul_le_mul_left p ih
        rw [mul_add, ← pow_succ' p a] at hv
        omega
    apply le_trans _ (Nat.mul_le_mul_left p ha)
    rw [mul_add, mul_add, mul_one, ← pow_succ' p a, mul_comm _ p]
  have hs : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [mul_left_comm, mul_add (p:ℝ), mul_one, mul_inv_cancel₀ hs.ne']
  exact_mod_cast hl

lemma Valid.inv {xs : List Slot} (v : Valid xs) :
    (mass xs : ℝ) * (1 + invSum (bases xs)) ≤ sig (mass xs) := by
  induction xs with
  | nil => simp [invSum, bases, sig]
  | cons x xs ih =>
    rw [v.sig_cons, mass_cons, bases_cons, invSum_cons, Nat.cast_mul, Nat.cast_mul]
    have ht := ih v.tail
    have ha := sig_power_inv v.head.1 v.head.2.2.1
    have h0 := invSum_nonneg (bases xs)
    refine le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity))
    rw [mul_mul_mul_comm]
    have hv := mul_nonneg (by positivity : 0 ≤ (x.1:ℝ)⁻¹) h0
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma sig5_lower (t : ℕ) : 31*5^t ≤ sig (5^(t+2)) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [show t+1+2 = (t+2)+1 by omega, sig_step Nat.prime_five, pow_succ' 5 t,
      mul_left_comm]
    omega

lemma Valid.sparse {xs : List Slot} (v : Valid xs) (hlen : xs.length = 8)
    (t : ℕ) (ht : sig (81*5^(t+2)*mass xs) ≤ 2*(81*5^(t+2)*mass xs)+22) :
    invSum (bases xs) ≤ 2/25 := by
  have hb : 3751 * (5^t * sig (mass xs)) ≤ 4050 * (5^t * mass xs) + 22 := by
    rw [v.factor] at ht
    have ha := (Nat.mul_le_mul_right (sig (mass xs))
      (Nat.mul_le_mul_left 121 (sig5_lower t))).trans ht
    rw [show 3751 * (5^t * sig (mass xs)) = 121*(31*5^t)*sig (mass xs) by ring,
      show 4050 * (5^t * mass xs) = 2*(81*5^(t+2)*mass xs) by ring]
    exact ha
  have hm := v.lower 13 fun x hx => (v.1 x hx).2.1
  rw [hlen] at hm
  have hp : 0 < 5^t := by positivity
  have hlarge := hm.trans (Nat.le_mul_of_pos_left (mass xs) hp)
  have hu : 25 * (5^t * sig (mass xs)) ≤ 27 * (5^t * mass xs) := by omega
  rw [mul_left_comm 25, mul_left_comm 27] at hu
  have hu' : (25:ℝ) * sig (mass xs) ≤ 27 * mass xs := by
    exact_mod_cast Nat.le_of_mul_le_mul_left hu hp
  have hp' : (0:ℝ) < mass xs := by exact_mod_cast v.pos
  apply (mul_le_mul_iff_right₀ hp').mp
  linarith [v.inv]

lemma Valid.flat {xs : List Slot} (v : Valid xs) (hlen : xs.length = 8)
    (hs : 2025 * mass xs < 10^21) (ht : invSum (bases xs) ≤ 2/25) :
    ∀ x ∈ xs, x.2 = 1 := by
  intro x hx
  have hp := (v.1 _ hx).2.2
  by_contra he
  obtain ⟨ds,hl,heq,hp',hu⟩ := v.repeated ⟨x,hx,by omega⟩
  have := nine ds (by omega) hp' (heq.trans_le ht)
  omega

lemma Valid.residue {xs : List Slot} (v : Valid xs) (he : ∀ x ∈ xs, x.2 = 1) :
    3 ∣ sig (mass xs) ∨ sig (mass xs) ≡ 2^xs.length [MOD 3] := by
  induction xs with
  | nil => right; simp [sig, Nat.ModEq]
  | cons x xs ih =>
    have hp := v.head.1
    have h3 : ¬ 3 ∣ x.1 := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      have := v.head.2.1
      omega
    have hmod : 3 ∣ x.1+1 ∨ x.1+1 ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
    rw [v.sig_cons, he x (by simp), sig_step hp, sig_zero, mul_one, List.length_cons, pow_succ' 2]
    rcases hmod with h|h
    · exact Or.inl (dvd_mul_of_dvd_left h _)
    rcases ih v.tail (fun y hy => he y (List.mem_cons_of_mem _ hy)) with h'|h'
    · exact Or.inl (dvd_mul_of_dvd_right h' _)
    exact Or.inr (h.mul h')

lemma sig5_mod (e : ℕ) : sig (5^e) % 3 ≤ 1 := by
  induction e with
  | zero => rw [sig_zero]
  | succ e ih => rw [sig_step Nat.prime_five]; omega

lemma Valid.exceptions {xs : List Slot} (v : Valid xs) (hlen : xs.length = 8)
    (he : ∀ x ∈ xs, x.2 = 1) (e : ℕ) (a : ℕ) (ha : sig (81*5^e*mass xs) = 2*(81*5^e*mass xs)+a) :
    a ≠ 2 ∧ a ≠ 7 ∧ a ≠ 11 ∧ a ≠ 22 := by
  have h2 : 2 ∣ sig (mass xs) := by
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      rw [v.sig_cons, he x (by simp), sig_step v.head.1, sig_zero, mul_one]
      have ho := Nat.odd_iff.mp (v.head.1.odd_of_ne_two (by have := v.head.2.1; omega))
      exact dvd_mul_of_dvd_left (by omega) _
  have h3 : sig (mass xs) % 3 ≤ 1 := by
    rcases v.residue he with h|h
    · omega
    rw [hlen] at h
    unfold Nat.ModEq at h
    omega
  have h11 : ¬ 11 ∣ 81*5^e*mass xs := by
    have hp : Nat.Prime 11 := by decide
    rw [hp.dvd_mul, hp.dvd_mul]
    exact fun h => h.elim (fun h' => h'.elim (by decide) (fun hd =>
      (by decide : ¬ 11 ∣ 5) (hp.dvd_of_dvd_pow hd))) (hp.coprime_iff_not_dvd.mp
        (v.small hp (by decide)))
  rw [v.factor] at ha
  have h3a : (121 * sig (5^e) * sig (mass xs)) % 3 ≤ 1 := by
    rw [Nat.mul_mod, Nat.mul_mod 121]
    have h5 := sig5_mod e
    have hs : sig (5^e) % 3 = 0 ∨ sig (5^e) % 3 = 1 := by omega
    rcases hs with hs|hs
    · rw [hs]
      norm_num
    · rw [hs]
      norm_num
      omega
  have h2a := dvd_mul_of_dvd_right h2 (121 * sig (5^e))
  have hn : 3 ∣ 81*5^e*mass xs := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have hn' : 11 ∣ 121 * sig (5^e) * sig (mass xs) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  omega

lemma one_five {xs : List Slot} (v : Valid xs) (hlen : xs.length = 8)
    (hs : 405 * mass xs < 10^21) (hw : (405*mass xs).Weird)
    (hd : ∀ d ∈ (405*mass xs).properDivisors, d.Deficient) : False := by
  have hc : Cover 405 3 0 107 :=
    fun k hk => ⟨k, le_rfl, by omega, fun _ => rfl, base405 k hk⟩
  have cover := hc.eight v hlen (v.base_avoid 1) hs (by decide) (by omega)
    (fun x ys he => by
      subst xs
      have := v.first hlen hw.1
      omega)
  have he := v.excess 1 hd
  let a := sig (405*mass xs) - 2*(405*mass xs)
  have ha : 60*a ≤ 405 * mass xs := he
  have h3 : a = 3*(a/3) := by
    change sig (81*5^1*mass xs)-2*(405*mass xs) =
      3*((sig (81*5^1*mass xs)-2*(405*mass xs))/3)
    rw [v.factor, sig_step Nat.prime_five, sig_zero]
    omega
  have ht := cover.hit (k := a/3) (by omega) (by omega)
  rw [← h3] at ht
  exact ht.excludes rfl (by have := v.pos; omega) hw

lemma many_five {xs : List Slot} (v : Valid xs) (hlen : xs.length = 8) (t : ℕ)
    (hs : 81*5^(t+2)*mass xs < 10^21) (hw : (81*5^(t+2)*mass xs).Weird)
    (hd : ∀ d ∈ (81*5^(t+2)*mass xs).properDivisors, d.Deficient) : False := by
  let a := sig (81*5^(t+2)*mass xs) - 2*(81*5^(t+2)*mass xs)
  have hpos := hw.1.pos
  have ha : 60*a ≤ 81*5^(t+2)*mass xs := v.excess _ hd
  have hbase : 81*5^(t+2) = 2025*5^t := by ring
  have ht : 0 < 5^t := by positivity
  have hb : 2025 * mass xs < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2025 ≤ 81*5^(t+2) by rw [hbase]; omega)) hs
  suffices Hit (81*5^(t+2)*mass xs) a from this.excludes rfl (by omega) hw
  by_cases hl : a < 23
  · have he : sig (81*5^(t+2)*mass xs) = 2*(81*5^(t+2)*mass xs)+a := by
      have hh : 2*(81*5^(t+2)*mass xs) < sig (81*5^(t+2)*mass xs) :=
        Nat.abundant_iff_sum_divisors.mp hw.1
      exact (Nat.add_sub_of_le hh.le).symm
    have hflat := v.flat hlen hb (v.sparse hlen t (by omega))
    have hs' := v.exceptions hlen hflat (t+2) a he
    apply (base2025 a (by omega) hs').lift
    rw [hbase]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hc := first5 t
  rw [← hbase] at hc
  have cover := hc.eight v hlen (v.base_avoid _) (by omega) (by omega) (by omega)
    (fun x ys he => by
      subst xs
      have hm := v.lower x.1 fun y hy => by
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_rfl
        exact (v.head.2.2.2 _ hy).le
      rw [hlen] at hm
      have hv : x.1 < 200 := by
        by_contra! h200
        have := (Nat.pow_le_pow_left h200 8).trans hm
        omega
      omega)
  have hu : a ≤ 1703*5^t * mass xs := by
    rw [hbase, mul_assoc] at ha
    rw [mul_assoc]
    omega
  simpa using cover.hit (by omega : 23 ≤ a) hu

lemma core {xs : List Slot} (v : Valid xs) (hlen : xs.length = 8) (e : ℕ) (he : 0 < e)
    (hs : 81*5^e*mass xs < 10^21) (hw : (81*5^e*mass xs).Weird)
    (hd : ∀ d ∈ (81*5^e*mass xs).properDivisors, d.Deficient) : False := by
  by_cases h : e = 1
  · subst e
    exact one_five v hlen hs hw hd
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ e by omega)
  rw [Nat.add_comm] at ht
  subst e
  exact many_five v hlen t hs hw hd

lemma tail_info {ys : List Slot} {p : ℕ} (hp : 13 ≤ p)
    (h : ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) p) : ∀ x ∈ ys, x.1.Prime ∧ 13 ≤ x.1 ∧ 0 < x.2 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,_,hpr,_,he,hrest⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨hpr, hp.trans hy, he⟩
    exact ih (by omega) hrest x hx

end OMA.OddWeird405

open OMA.OddWeird405

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  constructor
  · rintro xs ys ⟨hs,hy,hlen⟩ ⟨_,hp⟩
    simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hs
    obtain ⟨⟨a,b⟩,_,⟨_,ha,_,hb⟩,⟨⟨c,e⟩,_,⟨_,hc,he,_⟩,rfl,rfl⟩,rfl⟩ := hs
    have he' : 0 < e := he
    have ha' : 3 = a := ha
    have hb' : 4 = b := hb trivial
    have hc' : 5 = c := hc
    subst a b c
    have hv : Valid ys := ⟨tail_info (by decide : 13 ≤ 15) hy,
      (List.pairwise_append.mp hp).2.1⟩
    have h := core hv hlen e he'
    rw [mul_assoc] at h
    exact h
  · rintro xs ys ⟨hs,hy,hlen⟩ ⟨_,hp⟩
    simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hs
    obtain ⟨⟨a,b⟩,_,⟨_,ha,_,hb⟩,⟨⟨c,e⟩,_,⟨_,hc,_,he⟩,
      ⟨⟨p,f⟩,_,⟨hpr,hp',hf,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩ := hs
    have ha' : 3 = a := ha
    have hb' : 4 = b := hb trivial
    have hc' : 5 = c := hc
    have he' : 1 = e := he trivial
    have hp'' : 13 = p := hp'
    subst a b c e p
    have hv : Valid ((13,f)::ys) := by
      refine ⟨?_, (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2⟩
      intro y hy'
      rcases List.mem_cons.mp hy' with rfl|hy'
      · exact ⟨hpr, le_rfl, hf⟩
      exact tail_info (by decide : 13 ≤ 63) hy _ hy'
    have h := core hv (by simp [hlen]) 1 (by decide)
    rw [mul_assoc] at h
    exact h
