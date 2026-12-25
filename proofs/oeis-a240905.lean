import OMAStatements.S_oeis_a240905

-- Credit: @alireza-karimi for the first proof of A240905.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db95b54ea110024ccd359a5d275d05ef0b8f7b5c/proofs/oeis-a240905.lean
-- Generalize the modular theorem from A240669 to any finite index type.
-- Credit: @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
-- Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a240669.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/proofs/oeis-a240669.lean#L11-L154 (via LTS Wiki)
namespace OMA240669
open Finset

def v (p n : ℕ) := n.factorization p
def e (p n : ℕ) := v p n.factorial

lemma v_succ (p n : ℕ) : e p (n+1) = e p n + v p (n+1) := by
  simp [e, v, Nat.factorial_succ, Nat.factorial_ne_zero, add_comm]

lemma v_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ q, q ∣ p ^ (v p b + 1) → (q ∣ a ↔ q ∣ b)) : v p a = v p b := by
  apply le_antisymm
  · by_contra! hh
    have h1 : p ^ (v p b + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha).2 (by change _ ≤ v p a; omega)
    exact Nat.pow_succ_factorization_not_dvd hb hp ((h _ dvd_rfl).1 h1)
  · have h1 : p ^ (v p b) ∣ b := (hp.pow_dvd_iff_le_factorization hb).2 le_rfl
    exact (hp.pow_dvd_iff_le_factorization ha).1 ((h _ (by simp [pow_succ])).2 h1)

lemma e_forward (p X t : ℕ) (hp : p.Prime)
    (h : ∀ s, 0 < s → s ≤ t → p ^ (v p s + 1) ∣ X) :
    e p (X + t) = e p X + e p t := by
  induction t with
  | zero => simp [e, v]
  | succ t ih =>
    have hv : v p (X+(t+1)) = v p (t+1) := by
      apply v_eq hp (by omega) (by omega)
      intro q hq
      rw [add_comm X]
      exact (Nat.dvd_add_iff_left (hq.trans (h _ (by omega) le_rfl))).symm
    rw [← Nat.add_assoc, v_succ, ih (fun s hs ht => h s hs (by omega)), v_succ,
      Nat.add_assoc X t 1, hv, Nat.add_assoc]

def Q {ι : Type} [Fintype ι] (p : ι → ℕ) (t : ℕ) : ℕ :=
  ∏ i, ∏ s ∈ range (t+1), p i ^ (v (p i) s + 1)

lemma Q_pos {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (t : ℕ) : 0 < Q p t := by
  unfold Q
  exact prod_pos fun i _ => prod_pos fun s _ => pow_pos (hp i).pos _

lemma Q_dvd {ι : Type} [Fintype ι] (p : ι → ℕ) (t : ℕ) (i : ι) {s : ℕ} (hs : s ≤ t) :
    p i ^ (v (p i) s + 1) ∣ Q p t := by
  unfold Q
  exact (dvd_prod_of_mem (fun u => p i ^ (v (p i) u + 1)) (mem_range.2 (by omega))).trans
    (dvd_prod_of_mem _ (mem_univ i))

lemma e_backward (p Y l : ℕ) (hp : p.Prime) (hl : 0 < l) (hY : l < Y)
    (h : ∀ s, 0 < s → s < l → p ^ (v p s + 1) ∣ Y) :
    e p Y = e p (Y-l) + (e p (l-1) + v p Y) := by
  have hstep (r : ℕ) (hr : r < l) : e p (Y-1) = e p (Y-(r+1)) + e p r := by
    induction r with
    | zero => simp [e, v]
    | succ r ih =>
      have hv : v p (Y-(r+1)) = v p (r+1) := by
        apply v_eq hp (by omega) (by omega)
        intro q hq
        have hy := hq.trans (h (r+1) (by omega) hr)
        constructor
        · intro ha
          have hh := Nat.dvd_sub hy ha
          rwa [show Y - (Y-(r+1)) = r+1 by omega] at hh
        · exact Nat.dvd_sub hy
      rw [ih (by omega), show Y-(r+1) = (Y-(r+1+1))+1 by omega, v_succ, v_succ,
        show Y-(r+1+1)+1 = Y-(r+1) by omega, hv]
      ac_rfl
  have he := hstep (l-1) (by omega)
  rw [show l-1+1 = l by omega] at he
  conv_lhs => rw [show Y = (Y-1)+1 by omega, v_succ, he]
  rw [show Y-1+1 = Y by omega, add_assoc]

lemma v_prod {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (w : ι → ℕ) (i : ι) :
    v (p i) (∏ j, p j ^ w j) = w i := by
  rw [v, Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  rw [sum_eq_single i]
  · exact Nat.factorization_pow_self (hp i)
  · intro j hj hij
    rw [(hp j).factorization_pow, Finsupp.single_apply, if_neg (fun h => hij (hi h))]
  · simp

lemma modular {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (a : ι → ZMod m) : ∃ n, 0 < n ∧ d ∣ n ∧ ∀ i, (e (p i) n : ZMod m) = a i := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let f : ℕ → (ι → ZMod m) := fun n i => (e (p i) n : ZMod m)
  let S : ℕ → Finset (ι → ZMod m) := fun l => univ.filter (fun x => ∃ n, 0 < n ∧ l ∣ n ∧ f n = x)
  have memS (l x) : x ∈ S l ↔ ∃ n, 0 < n ∧ l ∣ n ∧ f n = x := by simp [S]
  have hex : ∃ c, ∃ l, 0 < l ∧ d ∣ l ∧ (S l).card = c := ⟨_, d, hd, dvd_rfl, rfl⟩
  obtain ⟨l, hl, hdl, hc⟩ := Nat.find_spec hex
  have stable (L : ℕ) (hL : 0 < L) (h : l ∣ L) : S L = S l := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨n, hn, hLn, rfl⟩ := (memS L x).1 hx
      exact (memS l _).2 ⟨n, hn, h.trans hLn, rfl⟩
    · rw [hc]
      exact Nat.find_min' hex ⟨L, hL, hdl.trans h, rfl⟩
  have hadd (x y) (hx : x ∈ S l) (hy : y ∈ S l) : x+y ∈ S l := by
    obtain ⟨t, ht, hlt, rfl⟩ := (memS l y).1 hy
    let L := l * Q p t
    have hsub : l ∣ L := dvd_mul_right _ _
    have hx' : x ∈ S L := by rw [stable L (Nat.mul_pos hl (Q_pos p hp t)) hsub]; exact hx
    obtain ⟨X, hX, hLX, rfl⟩ := (memS L x).1 hx'
    refine (memS l _).2 ⟨X+t, by omega, Nat.dvd_add (hsub.trans hLX) hlt, ?_⟩
    funext i
    change (e (p i) (X+t) : ZMod m) = (e (p i) X : ZMod m) + (e (p i) t : ZMod m)
    have hQ : Q p t ∣ X := (dvd_mul_left _ _).trans hLX
    rw [e_forward _ _ _ (hp i) (fun s _ hs => (Q_dvd p t i hs).trans hQ), Nat.cast_add]
  let L := l * (2 * Q p l)
  let w : ι → ℕ := fun i => (a i - ((e (p i) (l-1) : ZMod m) + (v (p i) L : ZMod m))).val
  let P := ∏ j, p j ^ w j
  let Y := L * P
  have hP : 0 < P := prod_pos fun j _ => pow_pos (hp j).pos _
  have hL : l < L := by
    have hh := Q_pos p hp l
    dsimp [L]
    nlinarith
  have hY : l < Y := hL.trans_le (by dsimp [Y]; exact Nat.le_mul_of_pos_right _ hP)
  have hlY : l ∣ Y := (dvd_mul_right l _).trans (dvd_mul_right L P)
  have hQY : Q p l ∣ Y := ((dvd_mul_left (Q p l) 2).trans (dvd_mul_left _ l)).trans (dvd_mul_right L P)
  have ha : f Y = f (Y-l) + a := by
    funext i
    change (e (p i) Y : ZMod m) = (e (p i) (Y-l) : ZMod m) + a i
    rw [e_backward _ _ _ (hp i) hl hY (fun s _ hs => (Q_dvd p l i hs.le).trans hQY), Nat.cast_add, Nat.cast_add]
    have hv : v (p i) Y = v (p i) L + w i := by
      change (L * P).factorization (p i) = _
      rw [Nat.factorization_mul (by omega : L ≠ 0) hP.ne', Finsupp.add_apply]
      change v (p i) L + v (p i) P = v (p i) L + w i
      rw [show v (p i) P = w i from v_prod p hp hi w i]
    rw [hv, Nat.cast_add]
    dsimp [w]
    rw [ZMod.natCast_zmod_val]
    abel
  let b := f (Y-l)
  have hb : b ∈ S l := (memS l _).2 ⟨Y-l, by omega, Nat.dvd_sub hlY dvd_rfl, rfl⟩
  have hb' : b+a ∈ S l := ha ▸ ((memS l _).2 ⟨Y, by omega, hlY, rfl⟩)
  let T : ↥(S l) → ↥(S l) := fun x => ⟨b+x, hadd b x hb x.prop⟩
  have hT : Function.Injective T := by
    intro x y h
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val h)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hT ⟨b+a, hb'⟩
  have hxa : (x : ι → ZMod m) = a := add_left_cancel (congrArg Subtype.val hx)
  obtain ⟨n, hn, hln, hfn⟩ := (memS l _).1 x.prop
  exact ⟨n, hn, hdl.trans hln, fun i => congrFun (hfn.trans hxa) i⟩



open OMA.S_oeis_a240905

/-- Force one exponent of exact 2-adic order j. At every other competing
prime the exponent is zero modulo a common, larger power of two. -/
lemma realize {t : ℕ} (ht : IsFD t) : ∃ k : ℕ, minFD k.factorial = t := by
  classical
  obtain ⟨p, j, hp, rfl⟩ := ht
  let t := p ^ (2 ^ j)
  have hpt : p ≤ t := Nat.le_pow (Nat.two_pow_pos _)
  have jt : j < t := Nat.lt_two_pow_self.trans (Nat.lt_pow_self hp.one_lt)
  let s := (range (t + 1)).filter Nat.Prime
  let a (i : ↥s) : ZMod (2 ^ t) := if i.val = p then ↑(2 ^ j : ℕ) else 0
  have prime (i : ↥s) := (mem_filter.mp i.property).2
  obtain ⟨k, hk, div, vals⟩ := modular (fun i : ↥s => i.val) prime Subtype.val_injective
    t (2 ^ t) (hp.pos.trans_le hpt) (Nat.two_pow_pos _) a
  have bound := Nat.le_of_dvd hk div
  have residue (q : ℕ) (hq : q.Prime) (small : q ≤ t) :
      (padicValNat q k.factorial : ZMod (2 ^ t)) = if q = p then ↑(2 ^ j : ℕ) else 0 := by
    simpa only [a, e, v, Nat.factorization_def _ hq] using
      vals ⟨q, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small), hq⟩⟩
  have pos {q : ℕ} (hq : q.Prime) (le : q ≤ t) : 0 < padicValNat q k.factorial := by
    have : Fact q.Prime := ⟨hq⟩
    exact one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) (hq.dvd_factorial.mpr (le.trans bound))
  have exactOrder : padicValNat 2 (padicValNat p k.factorial) = j := by
    have he := residue p hp hpt
    rw [if_pos rfl] at he
    have hm := (ZMod.natCast_eq_natCast_iff ..).mp he
    have hv : v 2 (2 ^ j) = j := Nat.factorization_pow_self Nat.prime_two
    rw [← Nat.factorization_def _ Nat.prime_two, ← hv]
    apply v_eq Nat.prime_two (pos hp hpt).ne' (Nat.two_pow_pos _).ne'
    intro d hd
    rw [hv] at hd
    have eq := hm.of_dvd (hd.trans (Nat.pow_dvd_pow 2 jt))
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨eq.symm.trans, eq.trans⟩
  let f (q : ℕ) := q ^ (2 ^ padicValNat 2 (padicValNat q k.factorial))
  refine ⟨k, ?_⟩
  change sInf (f '' (k.factorial.primeFactors : Set ℕ)) = t
  apply IsLeast.csInf_eq
  have hit : f p = t := by simp [f, exactOrder, t]
  refine ⟨⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_factorial.mpr (hpt.trans bound),
    Nat.factorial_ne_zero _⟩, hit⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have pr := Nat.prime_of_mem_primeFactors hq
  by_cases small : q ≤ t
  · by_cases eq : q = p
    · exact eq ▸ hit.ge
    have zero := residue q pr small
    rw [if_neg eq] at zero
    have big := (padicValNat_dvd_iff_le (pos pr small).ne').mp
      ((ZMod.natCast_eq_zero_iff ..).mp zero)
    exact le_trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) big))
      (Nat.lt_pow_self pr.one_lt).le
  · exact (le_of_not_ge small).trans (Nat.le_pow (Nat.two_pow_pos _))

end OMA240669

theorem OMA.solution : type_of% @OMA.S_oeis_a240905.main := by
  intro n _
  apply OMA240669.realize
  apply Nat.nth_mem_of_infinite
  exact Nat.infinite_setOfPred_prime.mono fun p hp => ⟨p, 0, hp, by simp⟩
