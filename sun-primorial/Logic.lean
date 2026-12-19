import Mathlib
import Raw

/-!
A quotient formula for the bits of a sieve of odd intervals.
The definition uses natural number operations reduced by the kernel.
-/

namespace OddInterval

theorem tile_step (v p : ℕ) (hp : 0 < p) :
    tile (v+p) p = 2^v + tile v p := by
  have hp' : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
  have hv : 1 ≤ (2:ℕ)^v := Nat.one_le_two_pow
  have he : (2:ℕ)^(v+p)-1 = (2^p-1)*2^v+(2^v-1) := by
    rw [pow_add, Nat.sub_mul, one_mul, mul_comm (2^p)]
    have := Nat.le_mul_of_pos_right (2^v) (show 0 < (2:ℕ)^p by omega)
    omega
  unfold tile
  rw [he, Nat.mul_add_div (by omega)]

theorem tile_bit (p : ℕ) (hp : 0 < p) (w i : ℕ) :
    (tile w p).testBit i = true ↔ i < w ∧ i%p = w%p := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hw : w < p
    · have hlt : (2:ℕ)^w < 2^p := Nat.pow_lt_pow_right (by decide) hw
      have hpos : 0 < (2:ℕ)^w := by positivity
      have hz : tile w p = 0 := Nat.div_eq_of_lt (by omega)
      rw [hz, Nat.zero_testBit]
      constructor
      · simp
      · rintro ⟨hi, h⟩
        rw [Nat.mod_eq_of_lt (hi.trans hw), Nat.mod_eq_of_lt hw] at h
        omega
    · obtain ⟨v, rfl⟩ : ∃ v, w = v+p := ⟨w-p, by omega⟩
      have h0 : tile v p < 2^v :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt (by positivity) (by decide))
      rw [tile_step _ _ hp, Nat.add_mod_right]
      by_cases hi : i < v
      · rw [Nat.testBit_two_pow_add_gt hi, ih v (by omega)]
        omega
      rw [show 2^v + tile v p = 2^v * 1 + tile v p by simp,
        Nat.testBit_two_pow_mul_add _ h0, if_neg hi]
      change (2^0 : ℕ).testBit (i-v) = true ↔ _
      rw [Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · intro h
        have : i = v := by omega
        simp [this, hp]
      · rintro ⟨hi',he⟩
        have h := (Nat.modEq_iff_dvd' (show v ≤ i by omega)).mp he.symm
        exact (Nat.eq_zero_of_dvd_of_lt h (by omega)).symm

theorem offset (p b i : ℕ) (hp : p.Prime) (h2 : 2 < p) :
    i % p = (b * (p/2)) % p ↔ p ∣ b+2*i := by
  have hpodd : 2*(p/2)+1 = p := by have := hp.eq_two_or_odd; omega
  have hx : p ∣ b + 2*(b*(p/2)) := by
    refine ⟨b, ?_⟩
    calc
      _ = (2*(p/2)+1)*b := by ring
      _ = p*b := by rw [hpodd]
  have hz := Nat.modEq_zero_iff_dvd.mpr hx
  constructor
  · intro h
    have he : i ≡ b*(p/2) [MOD p] := h
    exact Nat.modEq_zero_iff_dvd.mp (((he.mul_left 2).add_left b).trans hz)
  · intro h
    have he := (Nat.modEq_zero_iff_dvd.mpr h).trans hz.symm
    have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h =>
      h2.not_ge (Nat.le_of_dvd (by decide) h))
    exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' b he)

theorem mask_bit (p b w i : ℕ) (hp : p.Prime) (h2 : 2 < p) (hi : i < w) :
    (mask b w p).testBit i = true ↔ p ∣ b+2*i := by
  unfold mask
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight, ← tile_step w p hp.pos, tile_bit _ hp.pos, Nat.add_mod_right,
    Nat.mod_add_mod, ← offset p b i hp h2]
  let a := b*(p/2)%p
  have hv := Nat.mod_lt w hp.pos
  have hh : w%p + (i-a) < w+p := by omega
  have ha : w + (i-a) ≡ w [MOD p] ↔ p ∣ i-a := by
    have he := Nat.modEq_iff_dvd' (n := p) (show w ≤ w + (i-a) by omega)
    rw [Nat.add_sub_cancel_left] at he
    exact ⟨fun h => he.mp h.symm, fun h => (he.mpr h).symm⟩
  constructor
  · rintro ⟨hle, -, hr⟩
    have hd := ha.mp hr
    have hmod := (Nat.modEq_iff_dvd' (show a ≤ i from hle)).mpr hd
    exact hmod.symm.trans (Nat.mod_mod _ _)
  · intro h
    have hle : a ≤ i := by
      change i%p = a at h
      rw [← h]
      exact Nat.mod_le _ _
    have hmod : a ≡ i [MOD p] := (Nat.mod_mod _ _).trans h.symm
    exact ⟨hle, hh, ha.mpr ((Nat.modEq_iff_dvd' hle).mp hmod)⟩

theorem strike_bit (b w i : ℕ) (hi : i < w) (ds : List ℕ)
    (good : ∀ p ∈ ds, Nat.Prime p ∧ 2 < p ∧ p < 32768) (m : ℕ) :
    (strike b w ds.length (pack ds) m).testBit i = true ↔
        m.testBit i = true ∨ ∃ p ∈ ds, p ∣ b+2*i := by
  induction ds generalizing m with
  | nil => simp [strike]
  | cons p ds ih =>
    obtain ⟨hp, h2, hl⟩ := good p List.mem_cons_self
    have hr : pack (p :: ds) % 32768 = p := by
      rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    have hu : pack (p :: ds) >>> 15 = pack ds := by
      rw [Nat.shiftRight_eq_div_pow, pack, show 2^15 = (32768 : ℕ) by decide,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hl, zero_add]
    change (strike b w ds.length (pack (p :: ds) >>> 15)
      (m ||| mask b w (pack (p :: ds) % 32768))).testBit i = true ↔ _
    rw [hu, hr, ih (fun a ha => good a (List.mem_cons_of_mem _ ha)), Nat.testBit_or,
      Bool.or_eq_true, mask_bit p b w i hp h2 hi]
    simp [or_assoc]

theorem candidates_bit (b w bound i : ℕ) (hb : bound < b) (hlo : 2 ≤ bound) (ho : Odd b)
    (htop : b+2*w ≤ (bound+1)^2) (hi : i < w) (ds : List ℕ)
    (sound : ∀ p ∈ ds, Nat.Prime p ∧ 2 < p ∧ p ≤ bound)
    (complete : ∀ p : ℕ, p.Prime → 2 < p → p ≤ bound → p ∈ ds) (cap : bound < 32768) :
    (candidates b w ds.length (pack ds)).testBit i = true ↔ (b+2*i).Prime := by
  have hg : ∀ p ∈ ds, Nat.Prime p ∧ 2 < p ∧ p < 32768 := fun p h =>
    ⟨(sound p h).1, (sound p h).2.1, lt_of_le_of_lt (sound p h).2.2 cap⟩
  unfold candidates
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi,
    decide_true, Bool.true_and, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff]
  rw [ne_eq, strike_bit b w i hi ds hg]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · intro hn
    by_contra h
    have hp := Nat.minFac_prime (show b+2*i ≠ 1 by omega)
    have hd := Nat.minFac_dvd (b+2*i)
    have h2 : 2 < (b+2*i).minFac := by
      have := hp.two_le
      obtain ⟨k,hk⟩ := ho
      by_contra! hle
      rw [show (b+2*i).minFac = 2 by omega] at hd
      omega
    have hl : (b+2*i).minFac ≤ bound := by
      have hsq := Nat.minFac_sq_le_self (by omega) h
      by_contra! hgt
      have := Nat.pow_le_pow_left (show bound+1 ≤ (b+2*i).minFac by omega) 2
      omega
    exact hn ⟨_, complete _ hp h2 hl, hd⟩
  · rintro h ⟨p, hp, hd⟩
    have hl := (sound p hp).2
    rcases (Nat.dvd_prime h).mp hd with h1 | h1 <;> omega

end OddInterval

namespace PrimorialReader

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd61d5a6642ed47474b058d98be87a0740364fd4/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.lean#L3562-L3586 (via LTS Wiki)
theorem lowbit {Z N : ℕ} (hZ : Z ≠ 0) (hlt : Z < 2 ^ N) :
    ∃ r < N, Nat.gcd Z (2 ^ N) = 2 ^ r ∧ Z.testBit r = true := by
  obtain ⟨r, hr, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right Z (2 ^ N))
  have hdz : 2 ^ r ∣ Z := hg ▸ Nat.gcd_dvd_left Z (2 ^ N)
  have hrN : r < N := by
    rcases Nat.lt_or_ge r N with h | h
    · exact h
    · have : r = N := le_antisymm hr h
      subst this
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hZ) hdz) (not_le.mpr hlt)
  refine ⟨r, hrN, hg, ?_⟩
  obtain ⟨q, hq⟩ := hdz
  have hq2 : q % 2 = 1 := by
    by_contra hc
    have hq0 : q % 2 = 0 := by omega
    obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hq0
    have h1 : 2 ^ (r + 1) ∣ Z := ⟨q', by rw [hq, hq', pow_succ]; ring⟩
    have h2 : 2 ^ (r + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega)
    have h3 : 2 ^ (r + 1) ∣ 2 ^ r := hg ▸ Nat.dvd_gcd h1 h2
    have h4 := Nat.le_of_dvd (Nat.two_pow_pos r) h3
    rw [pow_succ] at h4
    have : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  simp [hq2]

set_option maxRecDepth 8192 in
theorem index_pow (i : ℕ) (hi : i < 256) : index (2^i) = i := by
  have h : ∀ j ∈ List.range 256, index (2^j) = j := by decide +kernel
  exact h i (List.mem_range.mpr hi)

theorem read_one (x : ℕ) (hx : x ≠ 0) (hb : x < 2^256) :
    let g := x.gcd (2^256)
    let i := index g
    i < 256 ∧ x.testBit i = true ∧
      (∀ j, (x-g).testBit j = true ↔ i < j ∧ x.testBit j = true) ∧
      (∀ j, x.testBit j = true → i ≤ j) := by
  obtain ⟨i, hi, he, ht⟩ := lowbit hx hb
  dsimp only
  rw [he, index_pow i hi]
  have hd : 2^i ∣ x := he ▸ Nat.gcd_dvd_left x (2^256)
  obtain ⟨m,hm⟩ := hd
  have hmod : m%2 = 1 := by
    rw [hm, Nat.testBit_two_pow_mul, Nat.sub_self, Nat.testBit_zero] at ht
    simpa using ht
  have hsmall : 2^i < (2:ℕ)^(i+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hsplit : x = 2^(i+1)*(m/2)+2^i := by
    calc
      _ = 2^i*(2*(m/2)+1) := by rwa [show 2*(m/2)+1 = m by omega]
      _ = _ := by ring
  refine ⟨hi, ht, ?_, ?_⟩
  · intro j
    rw [hsplit, Nat.add_sub_cancel, Nat.testBit_two_pow_mul_add _ hsmall, Nat.testBit_two_pow_mul]
    by_cases h : i < j
    · simp [h, show i+1 ≤ j by omega, show ¬j < i+1 by omega]
    · simp [h, show ¬j ≥ i+1 by omega]
  · intro j hj
    rw [hm, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact hj.1

def enumerateBits (fuel x : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ next y => if y = 0 then [] else
      let g := y.gcd (2^256)
      index g :: next (y-g)) fuel x

theorem ordered (fuel x lo : ℕ) (hb : x < 2^256)
    (enough : 256 ≤ lo+fuel) (hlo : ∀ i, x.testBit i = true → lo ≤ i) :
    (enumerateBits fuel x).Pairwise (· < ·) ∧
      ∀ j, j ∈ enumerateBits fuel x ↔ x.testBit j = true := by
  induction fuel generalizing x lo with
  | zero =>
    have hz : x = 0 := by
      by_contra h
      obtain ⟨hr, ht, _⟩ := read_one x h hb
      have := hlo _ ht
      omega
    simp [hz, enumerateBits]
  | succ n ih =>
    by_cases hz : x = 0
    · simp [hz, enumerateBits]
    obtain ⟨hr, ht, htail, hmin⟩ := read_one x hz hb
    let g := x.gcd (2^256)
    let a := index g
    have ha : lo ≤ a := hlo a ht
    have less : ∀ j, (x-g).testBit j = true → a+1 ≤ j :=
      fun j h => ((htail j).mp h).1
    obtain ⟨sorted, mem⟩ := ih (x-g) (a+1) (by omega) (by omega) less
    have eq : enumerateBits (n+1) x = a :: enumerateBits n (x-g) := by
      simp [enumerateBits, hz, a, g]
    rw [eq]
    constructor
    · exact List.pairwise_cons.mpr ⟨fun j hj => less j ((mem j).mp hj), sorted⟩
    · intro j
      rw [List.mem_cons, mem, htail]
      constructor
      · rintro (rfl | h)
        · exact ht
        · exact h.2
      · intro hj
        rcases (hmin j hj).eq_or_lt with he | hlt
        · exact .inl he.symm
        · exact .inr ⟨hlt, hj⟩

/-- A sequential reference computation. A terminal check is supplied by the continuation. -/
def replay (base : ℕ) (cont : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], r, c => cont r c
  | i :: is, r, c => if r = 37296024 then 0 else
      replay base cont is (r*(base+2*i)%43046721) (c+1)

theorem readWord_eq (base fuel x lo : ℕ) (cont : ℕ → ℕ → ℕ) (r c : ℕ)
    (hb : x < 2^256) (enough : 257 ≤ lo+fuel)
    (hlo : ∀ i, x.testBit i = true → lo ≤ i) (low : lo ≤ 256) :
    readWord base fuel x cont r c = replay base cont (enumerateBits fuel x) r c := by
  induction fuel generalizing x lo r c with
  | zero => omega
  | succ n ih =>
    by_cases hz : x = 0
    · simp [readWord, enumerateBits, hz, replay]
    obtain ⟨hr, ht, htail, _⟩ := read_one x hz hb
    let g := x.gcd (2^256)
    let a := index g
    have ha : lo ≤ a := hlo a ht
    have ha' : a < 256 := hr
    have less : ∀ j, (x-g).testBit j = true → a+1 ≤ j :=
      fun j h => ((htail j).mp h).1
    have h := ih (x-g) (a+1) (r*(base+2*a)%43046721) (c+1)
      (by omega) (by omega) less ha'
    change (bif Nat.beq x 0 then cont r c else
      bif Nat.beq r 37296024 then 0 else
      readWord base n (x-g) cont (r*(base+2*a)%43046721) (c+1)) = _
    have eq : enumerateBits (n+1) x = a :: enumerateBits n (x-g) := by
      simp [enumerateBits, hz, a, g]
    rw [eq, replay]
    have bx : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (by rwa [ne_eq, Nat.beq_eq])
    by_cases he : r = 37296024
    · simp [bx, he]
    · have br : Nat.beq r 37296024 = false := Bool.eq_false_iff.mpr (by rwa [ne_eq, Nat.beq_eq])
      simp [bx, br, he, h]

open OddInterval

/-- Each complete 256-bit piece of a certified sieve visits exactly the primes
in its odd interval in increasing order. -/
theorem window (b w bound o : ℕ) (hb : bound < b) (hlo : 2 ≤ bound) (ho : Odd b)
    (htop : b+2*w ≤ (bound+1)^2) (hw : o+256 ≤ w) (ds : List ℕ)
    (sound : ∀ p ∈ ds, Nat.Prime p ∧ 2 < p ∧ p ≤ bound)
    (complete : ∀ p : ℕ, p.Prime → 2 < p → p ≤ bound → p ∈ ds) (cap : bound < 32768)
    (cont : ℕ → ℕ → ℕ) (r c : ℕ) :
    let x := (candidates b w ds.length (pack ds) >>> o) % 2^256
    ∃ js : List ℕ, js.Pairwise (· < ·) ∧
      (∀ j, j ∈ js ↔ j < 256 ∧ (b+2*o+2*j).Prime) ∧
      readWord (b+2*o) 257 x cont r c = replay (b+2*o) cont js r c := by
  intro x
  have hx : x < 2^256 := Nat.mod_lt _ (by positivity)
  have lower : ∀ i, x.testBit i = true → 0 ≤ i := fun _ _ => Nat.zero_le _
  obtain ⟨sorted, mem⟩ := ordered 257 x 0 hx (by decide) lower
  refine ⟨enumerateBits 257 x, sorted, ?_, readWord_eq _ _ _ 0 _ _ _ hx (by decide) lower (by decide)⟩
  intro j
  rw [mem]
  unfold x
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
  by_cases hj : j < 256
  · rw [candidates_bit _ _ bound _ hb hlo ho htop (by omega) ds sound complete cap]
    rw [show b+2*(o+j) = b+2*o+2*j by omega]
  · simp [hj]

def seed : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

theorem seed_sound : ∀ p ∈ seed, Nat.Prime p ∧ 2 < p ∧ p ≤ 170 := by decide +kernel

theorem seed_complete (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (hl : p ≤ 170) : p ∈ seed := by
  have h : ∀ i ∈ List.range 171, Nat.Prime i → 2 < i → i ∈ seed := by decide +kernel
  exact h p (List.mem_range.mpr (by omega)) hp h2

def mid := candidates 171 14415 seed.length (pack seed)

theorem mid_bit (i : ℕ) (hi : i < 14415) :
    mid.testBit i = true ↔ (171+2*i).Prime :=
  candidates_bit 171 14415 170 i (by decide) (by decide) (by decide) (by decide)
    hi seed seed_sound seed_complete (by decide)

def divisors : List ℕ := seed ++
  ((List.range 14415).filter (fun i => mid.testBit i)).map (fun i => 171+2*i)

theorem divisors_sound : ∀ p ∈ divisors, Nat.Prime p ∧ 2 < p ∧ p ≤ 29000 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · have t := seed_sound p h
    exact ⟨t.1, t.2.1, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨hi, ht⟩ := List.mem_filter.mp hi
    have hu := List.mem_range.mp hi
    exact ⟨(mid_bit i hu).mp ht, by omega, by omega⟩

theorem divisors_complete (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (hl : p ≤ 29000) :
    p ∈ divisors := by
  apply List.mem_append.mpr
  by_cases ht : p ≤ 170
  · exact .inl (seed_complete p hp h2 ht)
  right
  have := hp.eq_two_or_odd
  let i := (p-171)/2
  have he : 171+2*i = p := by dsimp [i]; omega
  have hi : i < 14415 := by omega
  exact List.mem_map.mpr ⟨i, List.mem_filter.mpr
    ⟨List.mem_range.mpr hi, (mid_bit i hi).mpr (he.symm ▸ hp)⟩, he⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 25000000 in
theorem base_eq : divisors.length = 3152 ∧ pack divisors = packed := by decide +kernel

def terminal (r c : ℕ) : ℕ :=
  if r = 37296024 ∧ c = 43046721 then 1 else 0

theorem replay_append (b : ℕ) (cont : ℕ → ℕ → ℕ) (is js : List ℕ) :
    replay b cont (is ++ js) = replay b (replay b cont js) is := by
  induction is with
  | nil => funext r c; simp [replay]
  | cons i is ih => funext r c; simp only [List.cons_append, replay, ih]

theorem replay_translate (b : ℕ) (cont : ℕ → ℕ → ℕ) (js : List ℕ) :
    replay b cont (js.map (256+·)) = replay (b+512) cont js := by
  induction js with
  | nil => funext r c; simp [replay]
  | cons i is ih =>
    funext r c
    simp only [List.map_cons, replay, ih, show b+2*(256+i) = b+512+2*i by omega]

theorem readBlocks_spec (b n x : ℕ) (cont : ℕ → ℕ → ℕ) :
    ∃ js : List ℕ, js.Pairwise (· < ·) ∧
      (∀ j, j ∈ js ↔ j < 256*n ∧ x.testBit j = true) ∧
      readBlocks n b x cont = replay b cont js := by
  induction n generalizing b x with
  | zero => exact ⟨[], by simp, by simp, by funext r c; rfl⟩
  | succ n ih =>
    let y := x % 2^256
    let is := enumerateBits 257 y
    have hy : y < 2^256 := Nat.mod_lt _ (by positivity)
    have h0 : ∀ i, y.testBit i = true → 0 ≤ i := fun _ _ => Nat.zero_le _
    obtain ⟨hs,hm⟩ := ordered 257 y 0 hy (by decide) h0
    have left : ∀ j, j ∈ is ↔ j < 256 ∧ x.testBit j = true := by
      intro j
      rw [show is = enumerateBits 257 y by rfl, hm]
      simp only [y, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨js, hs', hm', he⟩ := ih (b+512) (x >>> 256)
    have right : ∀ j, j ∈ js ↔ j < 256*n ∧ x.testBit (256+j) = true := by
      intro j
      rw [hm', Nat.testBit_shiftRight]
    refine ⟨is ++ js.map (256+·), ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hs, hs'.map _ (fun a c h => by omega), ?_⟩
      intro a ha j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      have := ((left a).mp ha).1
      omega
    · intro j
      rw [List.mem_append, left, List.mem_map]
      constructor
      · rintro (⟨hj,ht⟩ | ⟨a,ha,rfl⟩)
        · exact ⟨by omega, ht⟩
        · obtain ⟨hl,ht⟩ := (right a).mp ha
          exact ⟨by omega, ht⟩
      · rintro ⟨hj,ht⟩
        by_cases hl : j < 256
        · exact .inl ⟨hl,ht⟩
        · have hj' : 256+(j-256) = j := by omega
          exact .inr ⟨j-256, (right (j-256)).mpr ⟨by omega,
            (congrArg (fun t => x.testBit t) hj').trans ht⟩, hj'⟩
    · rw [readBlocks, replay_append, replay_translate, he]
      funext r c
      exact readWord_eq _ _ _ 0 _ _ _ hy (by decide) h0 (by decide)

theorem interval_spec (b n : ℕ) (hb : 29000 < b) (ho : Odd b)
    (htop : b+2*(256*n) ≤ (29000+1)^2) (cont : ℕ → ℕ → ℕ) :
    ∃ js : List ℕ, js.Pairwise (· < ·) ∧
      (∀ j, j ∈ js ↔ j < 256*n ∧ (b+2*j).Prime) ∧
      readBlocks n b (candidates b (256*n) 3152 packed) cont = replay b cont js := by
  rw [← base_eq.1, ← base_eq.2]
  obtain ⟨js,hs,hm,he⟩ := readBlocks_spec b n
    (candidates b (256*n) divisors.length (pack divisors)) cont
  refine ⟨js,hs,?_,he⟩
  intro j
  rw [hm]
  by_cases hj : j < 256*n
  · rw [candidates_bit b _ 29000 j hb (by decide) ho htop hj divisors
      divisors_sound divisors_complete (by decide)]
  · simp [hj]

end PrimorialReader

