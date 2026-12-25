import OMAStatements.S_oeis_a241786

-- Credit: @mjsechrest2 for the first proof of A241786.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db95b54ea110024ccd359a5d275d05ef0b8f7b5c/proofs/oeis-a241786.lean
-- Reuse the stronger modular result from A240669 and count the prime
-- factors strictly below the first prime with odd valuation.

-- Credit: @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
-- Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a240669.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/proofs/oeis-a240669.lean#L11-L154 (via LTS Wiki)
namespace OMA240669
open Finset

def v (p n : ℕ) := n.factorization p
def e (p n : ℕ) := v p n.factorial

lemma v_succ (p n : ℕ) : e p (n + 1) = e p n + v p (n + 1) := by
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

def Q {k : ℕ} (p : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∏ i, ∏ s ∈ range (t+1), p i ^ (v (p i) s + 1)

lemma Q_pos {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (t : ℕ) : 0 < Q p t := by
  unfold Q
  exact prod_pos fun i _ => prod_pos fun s _ => pow_pos (hp i).pos _

lemma Q_dvd {k : ℕ} (p : Fin k → ℕ) (t : ℕ) (i : Fin k) {s : ℕ} (hs : s ≤ t) :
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

lemma v_prod {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (w : Fin k → ℕ) (i : Fin k) :
    v (p i) (∏ j, p j ^ w j) = w i := by
  rw [v, Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  rw [sum_eq_single i]
  · exact Nat.factorization_pow_self (hp i)
  · intro j hj hij
    rw [(hp j).factorization_pow, Finsupp.single_apply, if_neg (fun h => hij (hi h))]
  · simp

lemma modular {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (a : Fin k → ZMod m) : ∃ n, 0 < n ∧ d ∣ n ∧ ∀ i, (e (p i) n : ZMod m) = a i := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let f : ℕ → (Fin k → ZMod m) := fun n i => (e (p i) n : ZMod m)
  let S : ℕ → Finset (Fin k → ZMod m) := fun l => univ.filter (fun x => ∃ n, 0 < n ∧ l ∣ n ∧ f n = x)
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
  let w : Fin k → ℕ := fun i => (a i - ((e (p i) (l-1) : ZMod m) + (v (p i) L : ZMod m))).val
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
  have hxa : (x : Fin k → ZMod m) = a := add_left_cancel (congrArg Subtype.val hx)
  obtain ⟨n, hn, hln, hfn⟩ := (memS l _).1 x.prop
  exact ⟨n, hn, hdl.trans hln, fun i => congrFun (hfn.trans hxa) i⟩

/-- When q is the first failure on a sorted list, the prefix is the
filter below q. No information on values above q is needed. -/
lemma orderedPrefix (q : ℕ) (test : ℕ → Bool) (L : List ℕ)
    (order : L.Pairwise (· ≤ ·)) (mem : q ∈ L)
    (ok : ∀ x ∈ L, x ≤ q → (test x = true ↔ x < q)) :
    L.takeWhile test = L.filter (· < q) := by
  induction L with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    have le : x ≤ q := (List.mem_cons.mp mem).elim (fun h => h.ge) (first q)
    have hx := ok x List.mem_cons_self le
    rcases le.eq_or_lt with rfl | lt
    · have no : xs.filter (· < x) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [not_lt.mpr (first y hy)]
      have stop : test x = false := by simpa using hx
      simp [List.takeWhile, stop, no]
    · have tail := ih rest ((List.mem_cons.mp mem).resolve_left lt.ne')
        (fun y hy => ok y (List.mem_cons_of_mem _ hy))
      simp [List.takeWhile, hx.mpr lt, lt, tail]

end OMA240669

open OMA240669

theorem OMA.solution : type_of% @OMA.S_oeis_a241786.main := by
  intro n
  let P := Nat.nth Nat.Prime
  have hp : ∀ i, (P i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let q := P n
  have hq : q.Prime := hp n
  let p (i : Fin (n + 1)) := P i
  let target (i : Fin (n + 1)) : ZMod 2 := if p i < q then 0 else 1
  obtain ⟨N, pos, div, vals⟩ := modular p (fun i => hp _) (fun _ _ h => Fin.ext (mono.injective h))
    (2 * q) 2 (by have := hq.pos; positivity) (by decide) target
  have bound : q ≤ N := Nat.le_of_dvd pos ((dvd_mul_left q 2).trans div)
  obtain ⟨k, rfl⟩ := (dvd_mul_right 2 q).trans div
  refine ⟨k, by omega, ?_⟩
  let L := (2 * k).factorial.primeFactorsList.dedup
  have mem (x : ℕ) : x ∈ L ↔ x.Prime ∧ x ≤ 2 * k := by
    unfold L
    rw [List.mem_dedup, Nat.mem_primeFactorsList (Nat.factorial_ne_zero _)]
    exact and_congr_right fun hx => hx.dvd_factorial
  have order : L.Pairwise (· ≤ ·) :=
    (Nat.primeFactorsList_sorted _).pairwise.sublist (List.dedup_sublist _)
  let test (x : ℕ) := (2 * k).factorial.factorization x % 2 == 0
  change (L.takeWhile test).length = n
  rw [orderedPrefix q test L order ((mem q).mpr ⟨hq, bound⟩)]
  · have setEq : (L.filter (· < q)).toFinset = (Finset.range q).filter Nat.Prime := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, mem, decide_eq_true_eq,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.le.trans bound⟩,h.1⟩⟩
    rw [← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _), setEq,
      ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  · intro x hx le
    have hx' : P (Nat.count Nat.Prime x) = x := Nat.nth_count ((mem x).mp hx).1
    let i : Fin (n + 1) := ⟨Nat.count Nat.Prime x,
      Nat.lt_succ_of_le (mono.le_iff_le.mp (hx'.le.trans le))⟩
    have hpi : p i = x := hx'
    have h := congrArg ZMod.val (vals i)
    simp only [target, e, v, hpi, ZMod.val_natCast] at h
    by_cases hl : x < q <;> simp [test, h, hl]
