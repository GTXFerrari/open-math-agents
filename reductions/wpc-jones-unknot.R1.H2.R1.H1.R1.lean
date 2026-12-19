import OMAReductions.R_wpc_jones_unknot_R1_H2_R1

-- Reduction wpc-jones-unknot.R1.H2.R1.H1.R1 of step wpc-jones-unknot.R1.H2.R1.H1
-- Credit: @GTXFerrari

/-!
# Four-strand Jones detection via a circle bound and mirroring

For a word of length m on n+1 strands, let W be its writhe and r the number
of distinct generators occurring with negative sign. For odd writhe, Jones
polynomial one forces 2W + 2r ≤ m + n. Applied to the mirror this gives
the other direction with the positive generators. This estimate uses the
actual state graph of the statement. It does not assume a degree bound
or a theorem on the topology of the knot.

We prove mirroring for the bracket and for the given generating moves.
Thus only positive writhe is needed. At n = 3 and m ≥ 5 the estimate
excludes positive words, and W ≥ 5 requires m ≥ 9 and a repeated negative
generator. The two open tasks are low-writhe recognition and an algebraic
exclusion at high writhe. The latter is a sufficient condition.
-/

open OMA.S_wpc_jones_unknot
open scoped Classical BigOperators
open Finset LaurentPolynomial

namespace OMA.R_wpc_jones_unknot_R1_H2_R1_H1_R1

/-!
A circle coloring is determined by one bit at the left boundary, one bit for each
unused generator, and one jump for each cup except one per used generator.
Indeed each jump affects two consecutive columns equally. Closure forces the
sum of jumps at each generator to vanish, starting at the leftmost column.
This bounds the state circles without assuming braid invariance of the bracket.
-/

private lemma chooseReps {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (S : Finset α) :
    ∃ R ⊆ S, Set.InjOn f (R : Set α) ∧ R.image f = S.image f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp, rfl⟩
  | @insert a S _ ih =>
    obtain ⟨R, hR, hi, he⟩ := ih
    by_cases h : f a ∈ R.image f
    · exact ⟨R, hR.trans (subset_insert _ _), hi, by rw [image_insert, ← he, insert_eq_of_mem h]⟩
    refine ⟨insert a R, insert_subset_insert a hR, ?_, by rw [image_insert, image_insert, he]⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · rfl
    · exact (h (mem_image.mpr ⟨_, hy', hxy.symm⟩)).elim
    · exact (h (mem_image.mpr ⟨_, hx', hxy⟩)).elim
    · exact hi hx' hy' hxy

private lemma columnSum {A : Type} [AddCommGroup A] {m : ℕ}
    (x : Fin (m + 1) → A) :
    ∑ k : Fin m, (x k.succ - x k.castSucc) = x (Fin.last m) - x 0 := by
  rw [sum_sub_distrib]
  have e := (Fin.sum_univ_succ x).symm.trans (Fin.sum_univ_castSucc x)
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm, e, add_comm]

private lemma jumpsSum {A : Type} [AddCommGroup A] {m n : ℕ}
    (i : Fin m → Fin n) (d : Fin m → A) (x : Fin (m + 1) → Fin (n + 1) → A)
    (hc : ∀ j, x 0 j = x (Fin.last m) j)
    (hd : ∀ k : Fin m, ∀ j : Fin (n + 1), x k.succ j - x k.castSucc j =
      (if (i k).val = j.val then d k else 0) +
      (if (i k).val + 1 = j.val then d k else 0)) :
    ∀ l : ℕ, l ≤ n → (∑ k, if (i k).val = l then d k else 0) = 0 := by
  have step (l : ℕ) (hl : l ≤ n) :
      (∑ k, if (i k).val = l then d k else 0) +
        (∑ k, if (i k).val + 1 = l then d k else 0) = 0 := by
    let j : Fin (n + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    rw [← sum_add_distrib]
    calc
      _ = ∑ k : Fin m, (x k.succ j - x k.castSucc j) :=
        sum_congr rfl fun k _ => (hd k j).symm
      _ = 0 := by rw [columnSum (fun r => x r j), hc j, sub_self]
  intro l
  induction l with
  | zero => simpa using step 0 (Nat.zero_le _)
  | succ l ih =>
    intro hl
    simpa [ih (by omega)] using step (l + 1) hl

private lemma arcLabels {n : ℕ} {w : Word n} {s : Fin w.length → Bool}
    {A : Type} [AddCommGroup A]
    (x : Fin (w.length + 1) → Fin (n + 1) → A)
    (hx : ∀ r j t l, stateArc w s (r, j) (t, l) → x r j = x t l)
    (k : Fin w.length) (j : Fin (n + 1)) :
    let i := (w.get k).1
    let d := if s k then x k.succ i.castSucc - x k.castSucc i.castSucc else 0
    x k.succ j - x k.castSucc j =
      (if i.val = j.val then d else 0) + (if i.val + 1 = j.val then d else 0) := by
  let i := (w.get k).1
  dsimp only
  by_cases hs : s k = true
  · have top : x k.castSucc i.castSucc = x k.castSucc i.succ := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    have bot : x k.succ i.castSucc = x k.succ i.succ := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
    by_cases h : i.val = j.val
    · have : j = i.castSucc := Fin.ext h.symm
      subst j
      simp [hs, i]
    by_cases g : i.val + 1 = j.val
    · have : j = i.succ := Fin.ext g.symm
      subst j
      simp [hs, i] at top bot ⊢
      rw [top, bot]
    have st : x k.castSucc j = x k.succ j := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inl ⟨⟨rfl, rfl, trivial⟩, Ne.symm h, Ne.symm g⟩⟩
    simp only [i] at h g
    simp only [if_neg h, if_neg g, st, sub_self, add_zero]
  · have st : x k.castSucc j = x k.succ j := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs]; exact ⟨rfl, rfl, trivial⟩⟩
    simp [hs, st]

/-- Vanishing of the recorded data forces the entire labeling to vanish. -/
private lemma labelsZero {n : ℕ} {w : Word n} {s : Fin w.length → Bool}
    {A : Type} [AddCommGroup A]
    (x : Fin (w.length + 1) → Fin (n + 1) → A)
    (hx : ∀ r j t l, stateArc w s (r, j) (t, l) → x r j = x t l)
    (R : Finset (Fin w.length))
    (hi : Set.InjOn (fun k => (w.get k).1) (R : Set _))
    (h0 : x 0 0 = 0)
    (hcol : ∀ j : Fin n, j ∉ (univ.filter (fun k => s k = true)).image
        (fun k => (w.get k).1) → x 0 j.succ = 0)
    (hjump : ∀ k ∈ (univ.filter (fun k => s k = true)) \ R,
      x k.succ (w.get k).1.castSucc = x k.castSucc (w.get k).1.castSucc) :
    ∀ r j, x r j = 0 := by
  let i (k : Fin w.length) := (w.get k).1
  let d (k : Fin w.length) := if s k then
    x k.succ (i k).castSucc - x k.castSucc (i k).castSucc else 0
  have hc (j) : x 0 j = x (Fin.last w.length) j := hx _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  have sums := jumpsSum i d x hc (arcLabels x hx)
  have out (k : Fin w.length) (hk : k ∉ R) : d k = 0 := by
    by_cases hs : s k = true
    · have hh := hjump k (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs⟩, hk⟩)
      simp only [d, hs, if_true, i, hh, sub_self]
    · simp [d, hs]
  have dz (k) : d k = 0 := by
    by_cases hk : k ∈ R
    · have h := sums (i k).val (i k).isLt.le
      rw [sum_eq_single k] at h
      · simpa only [if_true] using h
      · intro l _ hne
        by_cases hl : l ∈ R
        · exact if_neg (fun e => hne (hi hl hk (Fin.ext e)))
        · simp [out l hl]
      · simp
    · exact out k hk
  have rows (r) (j) : x r j = x 0 j := by
    induction r using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hh := arcLabels x hx k j
      change x k.succ j - x k.castSucc j =
        (if (i k).val = j.val then d k else 0) +
        (if (i k).val + 1 = j.val then d k else 0) at hh
      simp only [dz, ite_self, add_zero, sub_eq_zero] at hh
      exact hh.trans ih
  intro r j
  rw [rows]
  induction j using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    by_cases hj : j ∈ (univ.filter (fun k => s k = true)).image (fun k => (w.get k).1)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hs := (mem_filter.mp hk).2
      have top : x k.castSucc (i k).castSucc = x k.castSucc (i k).succ := by
        apply hx
        exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
      rw [rows, rows k.castSucc] at top
      exact top.symm.trans ih
    · exact hcol j hj

/-- A state with q cups spanning r distinct adjacent generators has at most
    n + 1 + q - 2r circles. No assumption on the closure permutation is needed. -/
lemma circleBound {n : ℕ} (w : Word n) (s : Fin w.length → Bool) :
    let Q := univ.filter (fun k => s k = true)
    Nat.card (stateGraph w s).ConnectedComponent +
      2 * (Q.image (fun k => (w.get k).1)).card ≤ n + 1 + Q.card := by
  let Q := univ.filter (fun k => s k = true)
  let i (k : Fin w.length) := (w.get k).1
  let U := Q.image i
  obtain ⟨R, hR, hi, he⟩ := chooseReps i Q
  have cr : R.card = U.card := (card_image_iff.mpr hi).symm.trans (congrArg card he)
  let G := stateGraph w s
  let color (f : G.ConnectedComponent → ZMod 2) (r : Fin (w.length + 1)) (j : Fin (n + 1)) :=
    f (G.connectedComponentMk (r, j))
  let code (f : G.ConnectedComponent → ZMod 2) :
      ZMod 2 × (↥(Uᶜ) → ZMod 2) × (↥(Q \ R) → ZMod 2) :=
    (color f 0 0, fun j => color f 0 j.val.succ,
      fun k => color f k.val.succ (i k.val).castSucc - color f k.val.castSucc (i k.val).castSucc)
  have hinj : Function.Injective code := by
    intro f g e
    let x (r : Fin (w.length + 1)) (j : Fin (n + 1)) := color f r j - color g r j
    have hx : ∀ r j t l, stateArc w s (r, j) (t, l) → x r j = x t l := by
      intro r j t l ha
      have eq : G.connectedComponentMk (r, j) = G.connectedComponentMk (t, l) := by
        by_cases h : (r, j) = (t, l)
        · rw [h]
        · have a : G.Adj (r, j) (t, l) := ⟨h, Or.inl ha⟩
          exact SimpleGraph.ConnectedComponent.sound a.reachable
      simp only [x, color, eq]
    have hzero : ∀ r j, x r j = 0 := by
      refine labelsZero x hx R hi (sub_eq_zero.mpr (congrArg Prod.fst e)) ?_ ?_
      · intro j hj
        exact sub_eq_zero.mpr (congrFun (congrArg (fun z => z.2.1) e)
          (⟨j, mem_compl.mpr hj⟩ : ↥(Uᶜ)))
      · intro k hk
        have hk' := congrFun (congrArg (fun z => z.2.2) e) (⟨k, hk⟩ : ↥(Q \ R))
        change color f k.succ (i k).castSucc - color f k.castSucc (i k).castSucc =
          color g k.succ (i k).castSucc - color g k.castSucc (i k).castSucc at hk'
        dsimp only [x]
        rw [sub_eq_sub_iff_add_eq_add] at hk' ⊢
        exact hk'.trans (add_comm _ _)
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact sub_eq_zero.mp (hzero v.1 v.2)
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card (α := ↥(Uᶜ)), Nat.card_eq_fintype_card (α := ↥(Q \ R)),
    Fintype.card_coe, Fintype.card_coe, card_compl, Fintype.card_fin, card_sdiff_of_subset hR,
    cr, ← pow_add, ← pow_succ'] at hc
  have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hc
  have hU : U.card ≤ n := by simpa using card_le_univ U
  have hQ : U.card ≤ Q.card := card_image_le
  change Nat.card G.ConnectedComponent + 2 * U.card ≤ n + 1 + Q.card
  omega

/-- Each circle can only shift the exponent by two in either direction. -/
private lemma loopSupport (a b : ℤ) (l : ℕ)
    (h : ((T a * (-T 2 - T (-2)) ^ l : LaurentPolynomial ℤ).coeff b) ≠ 0) :
    a - 2 * (l : ℤ) ≤ b ∧ b ≤ a + 2 * (l : ℤ) := by
  induction l generalizing a with
  | zero =>
    rw [pow_zero, mul_one, T_apply] at h
    have he : a = b := by by_contra hh; exact h (if_neg hh)
    simp [he]
  | succ l ih =>
    rw [pow_succ', ← mul_assoc, mul_sub, mul_neg, ← T_add, ← T_add, sub_mul, neg_mul,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg, Finsupp.sub_apply,
      Finsupp.neg_apply] at h
    by_cases hx : (T (a + 2) * (-T 2 - T (-2)) ^ l : LaurentPolynomial ℤ).coeff b = 0
    · have hy : (T (a + -2) * (-T 2 - T (-2)) ^ l : LaurentPolynomial ℤ).coeff b ≠ 0 := by
        intro hz
        exact h (by rw [hx, hz, neg_zero, sub_zero])
      have := ih _ hy
      omega
    · have := ih _ hx
      omega

private lemma bracketRequired {n : ℕ} (w : Word n) (W : ℤ)
    (hw : W = ∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1)
    (ho : Odd W) (hj : jones w = 1) :
    bracket w = -T (3 * W) := by
  unfold jones at hj
  dsimp only at hj
  rw [← hw, if_neg (Int.not_even_iff_odd.mpr ho), map_neg, map_one, neg_one_mul,
    neg_mul, neg_eq_iff_eq_neg] at hj
  have h := congrArg (fun z : LaurentPolynomial ℤ => T (3 * W) * z) hj
  rwa [← mul_assoc, ← T_add, show 3 * W + -3 * W = 0 by ring, T_zero, one_mul,
    mul_neg, mul_one] at h

private lemma supportedState {n : ℕ} (w : Word n) (W : ℤ)
    (hw : W = ∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1)
    (ho : Odd W) (hj : jones w = 1) :
    ∃ s : Fin w.length → Bool,
      let a : ℤ := ∑ k, if s k = (w.get k).2 then -1 else 1
      let l := Nat.card (stateGraph w s).ConnectedComponent - 1
      a - 2 * (l : ℤ) ≤ 3 * W ∧ 3 * W ≤ a + 2 * (l : ℤ) := by
  have hbr := bracketRequired w W hw ho hj
  have hc : (bracket w).coeff (3 * W) ≠ 0 := by
    rw [hbr, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, T_apply, if_pos rfl]
    decide
  unfold bracket at hc
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hc
  obtain ⟨s, _, hs⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ⟨s, loopSupport _ _ _ hs⟩

/-- Deleting crossings cannot increase the number of repeated generators. -/
private lemma imageDefect {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (P Q : Finset α) :
    (P ∩ Q).card + (P.image f).card ≤ P.card + (Q.image f).card := by
  have h : P.image f ⊆ (P \ Q).image f ∪ Q.image f := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    by_cases hq : a ∈ Q
    · exact mem_union_right _ (mem_image_of_mem f hq)
    · exact mem_union_left _ (mem_image_of_mem f (mem_sdiff.mpr ⟨ha, hq⟩))
  have hc := (card_le_card h).trans (card_union_le _ _)
  have hd : ((P \ Q).image f).card ≤ (P \ Q).card := card_image_le
  have he := card_sdiff_add_card_inter P Q
  omega

private lemma weightIdentity {m : ℕ} (t s : Fin m → Bool) :
    let W : ℤ := ∑ k, if t k then (1 : ℤ) else -1
    let a : ℤ := ∑ k, if s k = t k then -1 else 1
    let N := univ.filter (fun k => t k = false)
    let Q := univ.filter (fun k => s k = true)
    W + 2 * (N.card : ℤ) = m ∧ a + 2 * (Q.card : ℤ) = W + 4 * ((N ∩ Q).card : ℤ) := by
  have count (S : Finset (Fin m)) :
      (S.card : ℤ) = ∑ k : Fin m, if k ∈ S then (1 : ℤ) else 0 := by simp
  dsimp only
  constructor
  · rw [count, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin m, (1 : ℤ) := by
        apply sum_congr rfl
        intro k _
        cases h : t k <;> simp [h]
      _ = m := by simp
  · rw [count, count, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    cases h : t k <;> cases g : s k <;> norm_num [h, g]

/-- The number of distinct negative generators is a correction term in the
    upper writhe bound. Each first occurrence consumes an independent jump. -/
lemma writheBound {n : ℕ} (w : Word n) (W : ℤ)
    (hw : W = ∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1)
    (ho : Odd W) (hj : jones w = 1) :
    let N := univ.filter (fun k : Fin w.length => (w.get k).2 = false)
    2 * W + 2 * ((N.image (fun k => (w.get k).1)).card : ℤ) ≤ w.length + (n : ℤ) := by
  obtain ⟨s, ha⟩ := supportedState w W hw ho hj
  let N := univ.filter (fun k : Fin w.length => (w.get k).2 = false)
  let Q := univ.filter (fun k => s k = true)
  have hb := circleBound w s
  have hp : 0 < Nat.card (stateGraph w s).ConnectedComponent := Nat.card_pos
  have hd := imageDefect (fun k => (w.get k).1) N Q
  have he := weightIdentity (fun k => (w.get k).2) s
  dsimp only [N, Q] at *
  omega

/-! Mirroring leaves the state graph unchanged and inverts the Laurent variable. -/

private lemma sameCircles {n : ℕ} {w v : Word n} (h : w.length = v.length)
    (hi : ∀ k, (v.get (finCongr h k)).1 = (w.get k).1)
    (s : Fin w.length → Bool) (t : Fin v.length → Bool)
    (hs : ∀ k, t (finCongr h k) = s k) :
    Nat.card (stateGraph w s).ConnectedComponent =
      Nat.card (stateGraph v t).ConnectedComponent := by
  let e : StateVertex w ≃ StateVertex v :=
    Equiv.prodCongr (finCongr (congrArg Nat.succ h)) (Equiv.refl _)
  have arc (a b) : stateArc v t (e a) (e b) ↔ stateArc w s a b := by
    have ef (x) : (e x).1.val = x.1.val := rfl
    have es (x) : (e x).2 = x.2 := rfl
    have ek (k) : (finCongr h k).val = k.val := rfl
    unfold stateArc
    simp only [ef, es]
    apply or_congr
    · rw [← h]
    · constructor
      · rintro ⟨l, hl⟩
        obtain ⟨k, rfl⟩ := (finCongr h).surjective l
        exact ⟨k, by simpa only [hi, hs, ek] using hl⟩
      · rintro ⟨k, hk⟩
        exact ⟨finCongr h k, by simpa only [hi, hs, ek] using hk⟩
  let E : SimpleGraph.Iso (stateGraph w s) (stateGraph v t) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change e a ≠ e b ∧ (stateArc v t (e a) (e b) ∨ stateArc v t (e b) (e a)) ↔
          a ≠ b ∧ (stateArc w s a b ∨ stateArc w s b a)
        rw [arc, arc, e.injective.ne_iff] }
  exact Nat.card_congr E.connectedComponentEquiv

private lemma mirrorBracket {n : ℕ} (w v : Word n) (h : w.length = v.length)
    (hg : ∀ k, v.get (finCongr h k) = ((w.get k).1, !(w.get k).2)) :
    invert (bracket w) = bracket v := by
  let e := finCongr h
  let E := Equiv.arrowCongr e (Equiv.refl Bool)
  unfold bracket
  rw [map_sum]
  apply Fintype.sum_equiv E
  intro s
  have hs (k) : E s (finCongr h k) = s k := by
    change s (e.symm (e k)) = s k
    rw [e.symm_apply_apply]
  have hc := sameCircles h (fun k => by rw [hg]) s (E s) hs
  have hw : -(∑ k, if s k = (w.get k).2 then (-1 : ℤ) else 1) =
      ∑ l, if E s l = (v.get l).2 then (-1 : ℤ) else 1 := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (finCongr h)
    intro k
    rw [hs, hg]
    cases s k <;> cases (w.get k).2 <;> norm_num
  rw [map_mul, invert_T, hw, map_pow, map_sub, map_neg, invert_T, invert_T, neg_neg, hc]
  rw [show (-T (-2) - T 2 : LaurentPolynomial ℤ) = -T 2 - T (-2) by abel]

private lemma mirrorData {n : ℕ} (w : Word n) (W : ℤ)
    (hw : W = ∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1)
    (ho : Odd W) (hj : jones w = 1) :
    let v : Word n := w.map (fun c => (c.1, !c.2))
    (-W) = (∑ k : Fin v.length, if (v.get k).2 then (1 : ℤ) else -1) ∧
      jones v = 1 := by
  let v : Word n := w.map (fun c => (c.1, !c.2))
  have h : w.length = v.length := (List.length_map _).symm
  have hg (k) : v.get (finCongr h k) = ((w.get k).1, !(w.get k).2) := by
    simp [v, finCongr]
  have hv : -W = (∑ k : Fin v.length, if (v.get k).2 then (1 : ℤ) else -1) := by
    rw [hw, ← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (finCongr h)
    intro k
    rw [hg]
    cases (w.get k).2 <;> norm_num
  refine ⟨hv, ?_⟩
  have hm := congrArg (invert (R := ℤ)) hj
  change jones v = 1
  unfold jones at hm ⊢
  dsimp only at hm ⊢
  rw [← hw, if_neg (Int.not_even_iff_odd.mpr ho), map_mul, map_mul, invert_C, invert_T,
    mirrorBracket w v h hg, map_one] at hm
  rw [← hv, if_neg (Int.not_even_iff_odd.mpr (by simpa using ho)),
    show -3 * -W = -(-3 * W) by ring]
  exact hm

/-- Derive the negative braid relation using precisely the moves allowed by
the statement, which supplies the positive relation only. -/
private lemma cancelTriple {n : ℕ} (p q : Word n) (i j : Fin n) (s : Bool) :
    Relation.EqvGen MarkovMove
      ⟨n, p ++ [(i,s),(j,s),(i,s),(i,!s),(j,!s),(i,!s)] ++ q⟩ ⟨n, p ++ q⟩ := by
  have h1 := MarkovMove.cancel n (p ++ [(i,s),(j,s)]) ([(j,!s),(i,!s)] ++ q) i s
  have h2 := MarkovMove.cancel n (p ++ [(i,s)]) ([(i,!s)] ++ q) j s
  have h3 := MarkovMove.cancel n p q i s
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 h3 ⊢
  exact .trans _ _ _ (.rel _ _ h1) (.trans _ _ _ (.rel _ _ h2) (.rel _ _ h3))

private lemma negBraid {n : ℕ} (p q : Word n) (i j : Fin n) (h : i.val + 1 = j.val) :
    Relation.EqvGen MarkovMove
      ⟨n, p ++ [(i,false),(j,false),(i,false)] ++ q⟩
      ⟨n, p ++ [(j,false),(i,false),(j,false)] ++ q⟩ := by
  let a : Word n := [(i,false),(j,false),(i,false)]
  let b : Word n := [(j,false),(i,false),(j,false)]
  have h1 := cancelTriple (p ++ a) q j i true
  have h2 := MarkovMove.braidRelation n (p ++ a) (b ++ q) i j h
  have h3 := cancelTriple p (b ++ q) i j false
  simp only [a, b, Bool.not_true, Bool.not_false, List.append_assoc, List.cons_append,
    List.nil_append] at h1 h2 h3 ⊢
  exact .trans _ _ _ (.symm _ _ h1) (.trans _ _ _ (.symm _ _ (.rel _ _ h2)) h3)

private lemma mirrorMoves {b c : Braid} (h : Relation.EqvGen MarkovMove b c) :
    let f : Braid → Braid := fun z => ⟨z.1, z.2.map fun x => (x.1, !x.2)⟩
    Relation.EqvGen MarkovMove (f b) (f c) := by
  let f : Braid → Braid := fun z => ⟨z.1, z.2.map fun x => (x.1, !x.2)⟩
  change Relation.EqvGen MarkovMove (f b) (f c)
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  | rel _ _ hm =>
    cases hm with
    | cancel n p q i s =>
      simp only [f, List.map_append, List.map_cons, List.map_nil]
      exact .rel _ _ (.cancel n _ _ i (!s))
    | commute n p q i j s t h =>
      simp only [f, List.map_append, List.map_cons, List.map_nil]
      exact .rel _ _ (.commute n _ _ i j (!s) (!t) h)
    | braidRelation n p q i j h =>
      simp only [f, List.map_append, List.map_cons, List.map_nil]
      exact negBraid _ _ i j h
    | rotate n w c =>
      simp only [f, List.map_append, List.map_cons, List.map_nil]
      exact .rel _ _ (.rotate n _ _)
    | stabilize n w s =>
      simp only [f, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
      have h := MarkovMove.stabilize n (w.map (fun c => (c.1, !c.2))) (!s)
      rw [List.map_map] at h
      exact .rel _ _ h

/-- Low-writhe recognition, with at least one negative generator and
    the necessary crossing bound. -/
def H1 : Prop :=
  ∀ (w : Word 3) (W : ℤ), 5 ≤ w.length → Odd w.length →
    W = (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) →
    (W = 1 ∨ W = 3) →
    (∀ i : Fin 3, ∃ c ∈ w, c.1 = i) → closesToKnot w →
    let N := univ.filter (fun k : Fin w.length => (w.get k).2 = false)
    let r := (N.image (fun k => (w.get k).1)).card
    0 < r → 2 * W + 2 * (r : ℤ) ≤ w.length + (3 : ℤ) →
    jones w = 1 → Relation.EqvGen MarkovMove ⟨3, w⟩ ⟨0, []⟩

/-- High-writhe exclusion. Here it suffices to rule out a single bracket
    value, and at least one negative generator must be repeated. -/
def H2 : Prop :=
  ∀ (w : Word 3) (W : ℤ), 9 ≤ w.length → Odd w.length →
    W = (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) →
    5 ≤ W → Odd W →
    (∀ i : Fin 3, ∃ c ∈ w, c.1 = i) → closesToKnot w →
    let N := univ.filter (fun k : Fin w.length => (w.get k).2 = false)
    let r := (N.image (fun k => (w.get k).1)).card
    0 < r → r < N.card → 2 * W + 2 * (r : ℤ) ≤ w.length + (3 : ℤ) →
    bracket w ≠ -T (3 * W)

theorem main : H1 → H2 → OMA.R_wpc_jones_unknot_R1_H2_R1.H1 := by
  intro h1 h2
  have positiveCase (w : Word 3) (W : ℤ)
      (hl : 5 ≤ w.length) (hol : Odd w.length)
      (hw : W = ∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1)
      (ho : Odd W) (hpos : 0 < W)
      (hgen : ∀ i : Fin 3, ∃ c ∈ w, c.1 = i) (hk : closesToKnot w) (hj : jones w = 1) :
      Relation.EqvGen MarkovMove ⟨3, w⟩ ⟨0, []⟩ := by
    let N := univ.filter (fun k : Fin w.length => (w.get k).2 = false)
    let U := N.image (fun k => (w.get k).1)
    have hb : 2 * W + 2 * (U.card : ℤ) ≤ w.length + (3 : ℤ) := writheBound w W hw ho hj
    have he : W + 2 * (N.card : ℤ) = w.length := by
      rw [hw]
      exact (weightIdentity (fun k => (w.get k).2) (fun _ => false)).1
    have hN : 0 < N.card := by omega
    have hr : 0 < U.card := card_pos.mpr ((card_pos.mp hN).image _)
    by_cases h : 5 ≤ W
    · exact (h2 w W (by omega) hol hw h ho hgen hk hr (by change U.card < N.card; omega)
        hb (bracketRequired w W hw ho hj)).elim
    · exact h1 w W hl hol hw (by obtain ⟨k, h⟩ := ho; omega) hgen hk hr hb hj
  intro w hl hol ho hgen hk hj
  let W := ∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1
  change Odd W at ho
  by_cases hp : 0 < W
  · exact positiveCase w W hl hol rfl ho hp hgen hk hj
  let v : Word 3 := w.map (fun c => (c.1, !c.2))
  obtain ⟨hw', hj'⟩ := mirrorData w W rfl ho hj
  have hg' (i : Fin 3) : ∃ c ∈ v, c.1 = i := by
    obtain ⟨c, hc, hi⟩ := hgen i
    exact ⟨(c.1, !c.2), List.mem_map.mpr ⟨c, hc, rfl⟩, hi⟩
  have hk' : closesToKnot v := by
    unfold closesToKnot at hk ⊢
    simp only [v, List.map_map, Function.comp_def]
    exact hk
  have hlen : v.length = w.length := List.length_map _
  have he := positiveCase v (-W) (hlen.symm ▸ hl) (hlen.symm ▸ hol) hw'
    (by simpa using ho) (by obtain ⟨k, h⟩ := ho; omega) hg' hk' hj'
  have hm := mirrorMoves he
  simpa [v, List.map_map, Function.comp_def] using hm

end OMA.R_wpc_jones_unknot_R1_H2_R1_H1_R1
