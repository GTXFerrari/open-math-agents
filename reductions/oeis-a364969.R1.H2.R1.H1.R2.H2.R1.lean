import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2

-- Credit: @GTXFerrari
/-!
# A364969 via neighboring subtrees

Source https://oeis.org/A364969, conjecture of Tanmaya Mohanty.
This reduces the quadratic count comparison in @TheBeems' PR #285247.
The parent links are related to the cut forest of @ordinarybob. Here we
work with all descendants in a finite prefix, with no escape assumption.

Give each even vertex i+1 the parent a(i). Every parent is earlier, and
a(i+1) = a(a(i)) says that labels agree across an edge. Odd vertices
are roots. The table w(j) counts j and all its descendants. We prove
existence and uniqueness on the prefix and use two counting identities.

* The count of x is the sum of the sizes of all odd roots labeled x.
* For each such root i before the end, i+1 is a child of vertex x.
  The subtrees at these neighbors are disjoint. Together with x they
  have size w(x), which is at most the count of a(x).

Thus a comparison of neighboring subtree sizes transfers to a comparison
of entire label counts. The last unmatched root, if any, has size one.
Only even prefixes need to be tested. For labels x ≥ 3 other than 3 and
5 we prove 2*a(x) ≤ x by pairing adjacent positions. A factor of four
therefore suffices. At 3 and 5 a factor of two suffices. This argument
removes the threshold on the count of x.

Both local subtree estimates are open. A separate finite experiment
checked all prefixes through 10^9. The largest observed ratios were
2 at n=12, i=5 and 3 at n=36, i=9 in H1 and H2 respectively.
These experiments are independent of the formal proof.
-/

namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R1

open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1 (rank_step rank_monotone bounds read_even odd_rank prefix_member)
open Finset

/-- Parent links go strictly backward. -/
lemma link {i : ℕ} (hi : 1 ≤ i) : 1 ≤ a i ∧ a i ≤ i := by
  have := bounds i hi
  omega

/-- Existence of the subtree sizes, by filling the table from right to left. -/
lemma weights (n : ℕ) :
    ∃ w : ℕ → ℕ, ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0 := by
  suffices h : ∀ d, ∃ w : ℕ → ℕ, ∀ j, 1 ≤ j → j ≤ n → n < j + d →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0 by
    obtain ⟨w, hw⟩ := h n
    exact ⟨w, fun j p q => hw j p q (by omega)⟩
  intro d
  induction d with
  | zero => exact ⟨fun _ => 0, fun _ _ _ h => by omega⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    let k := n - d
    let t := 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = k then w (i+1) else 0
    let u := Function.update w k t
    refine ⟨u, ?_⟩
    intro j hj jl jd
    have kj : k ≤ j := by unfold k; omega
    have same : (∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then u (i+1) else 0) =
        ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0 := by
      apply sum_congr rfl
      intro i hi
      have := link (mem_Ico.mp hi).1
      split
      · exact Function.update_of_ne (by omega : i+1 ≠ k) _ _
      · rfl
    rw [same]
    by_cases e : j = k
    · subst j
      exact Function.update_self _ _ _
    · rw [show u j = w j by exact Function.update_of_ne e _ _]
      exact hw j hj jl (by unfold k at e; omega)

/-- Count all positions with a given label. -/
lemma count_fiber (n x : ℕ) :
    (pre n).count x = ∑ i ∈ Ico 1 (n+1), if a i = x then 1 else 0 := by
  induction n with
  | zero => simp [pre]
  | succ n ih => rw [rank_step, sum_Ico_succ_top (by omega : 1 ≤ n+1), ih]

/-- Sum the recurrence on a set of vertices. Each nonroot weight occurs once
on the right exactly when its parent lies in the set. -/
lemma balance {n : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ j ∈ Ico 1 (n+1), if P j then w j else 0) =
    (∑ j ∈ Ico 1 (n+1), if P j then 1 else 0) +
    ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ P (a i) then w (i+1) else 0 := by
  have inner : ∀ i ∈ Ico 1 n,
      (∑ j ∈ Ico 1 (n+1), if P j then
        (if i % 2 = 1 ∧ a i = j then w (i+1) else 0) else 0) =
      if i % 2 = 1 ∧ P (a i) then w (i+1) else 0 := by
    intro i hi
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    have := link il
    rw [sum_eq_single_of_mem (a i) (mem_Ico.mpr (by omega))]
    · by_cases h : P (a i) <;> simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  rw [← sum_congr (s₁ := Ico 1 n) rfl inner, sum_comm (s := Ico 1 n), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨jl,ju⟩ := mem_Ico.mp hj
  by_cases p : P j
  · simpa only [if_pos p] using hw j jl (by omega)
  · simp [p]

/-- The incoming links are indexed by odd predecessors rather than even children. -/
lemma incoming (n : ℕ) (w : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j ∈ Ico 1 (n+1), if j % 2 = 0 ∧ P (a (j-1)) then w j else 0) =
      ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ P (a i) then w (i+1) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1), ih]
    by_cases hn : 1 ≤ n
    · rw [sum_Ico_succ_top hn, Nat.add_sub_cancel]
      simp only [show (n+1)%2 = 0 ↔ n%2 = 1 by omega]
    · have hn0 : n = 0 := by omega
      subst n
      simp

lemma parent_label {j : ℕ} (hj : 1 ≤ j) (ev : j % 2 = 0) :
    a (j-1) < j ∧ a j = a (a (j-1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have := link (by omega : 1 ≤ i)
  exact ⟨by rw [Nat.succ_sub_one]; omega, read_even (by omega) ev⟩

/-- Summing on a label fiber cancels every even child. Only odd roots remain. -/
lemma root_sum {n : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) (x : ℕ) :
    (pre n).count x =
      ∑ i ∈ Ico 1 (n+1), if i % 2 = 1 ∧ a i = x then w i else 0 := by
  have h := balance hw (fun i => a i = x)
  rw [← incoming n w (fun i => a i = x)] at h
  rw [count_fiber]
  apply Nat.add_right_cancel (m :=
    ∑ i ∈ Ico 1 (n+1), if i % 2 = 0 ∧ a (a (i-1)) = x then w i else 0)
  rw [← h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases ev : j % 2 = 0
  · have q := (parent_label (mem_Ico.mp hj).1 ev).2
    simp [ev,q]
  · simp [show j%2=1 by omega]

/-- Only one subtree is counted by w(x). Its vertices all have label a(x). -/
lemma subtree_bound {n x : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (hx : 1 ≤ x) (xn : x ≤ n) : w x ≤ (pre n).count (a x) := by
  let P := fun j => x ≤ j ∧ a j = a x
  have h := balance hw P
  rw [← incoming] at h
  have mass : (∑ i ∈ Ico 1 (n+1), if P i then 1 else 0) ≤ (pre n).count (a x) := by
    rw [count_fiber]
    apply sum_le_sum
    intro j _
    dsimp [P]
    split_ifs <;> grind
  have sing : (∑ j ∈ Ico 1 (n+1), if j = x then w j else 0) = w x := by
    rw [sum_ite_eq', if_pos (mem_Ico.mpr (by omega))]
  have own : w x + (∑ j ∈ Ico 1 (n+1), if j % 2 = 0 ∧ P (a (j-1)) then w j else 0) ≤
      ∑ j ∈ Ico 1 (n+1), if P j then w j else 0 := by
    rw [← sing, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    by_cases ev : j % 2 = 0
    · obtain ⟨lt,eq⟩ := parent_label (mem_Ico.mp hj).1 ev
      dsimp [P]
      split_ifs <;> grind
    · dsimp [P]
      split_ifs <;> grind
  omega

/-- The final vertex is a leaf, so its possible unmatched root costs only one unit. -/
lemma last_leaf {n : ℕ} {w : ℕ → ℕ} (hp : 1 ≤ n)
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) : w n = 1 := by
  rw [hw n hp le_rfl]
  rw [sum_eq_zero, add_zero]
  intro i hi
  obtain ⟨p,u⟩ := mem_Ico.mp hi
  have := link p
  exact if_neg (by omega)

/-- A comparison at neighboring positions implies a comparison between total
counts in the two label fibers. There is no count threshold in this lemma. -/
lemma pair_transfer {n x b : ℕ} {w : ℕ → ℕ} (hx : 1 ≤ x) (hb : 1 ≤ b)
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (pairs : ∀ i, 1 ≤ i → i < n → i % 2 = 1 → a i = x → w i ≤ b * w (i+1)) :
    (pre n).count x ≤ b * (pre n).count (a x) := by
  by_cases xn : x ≤ n
  · have ge := subtree_bound hw hx xn
    have hn : 1 ≤ n := by omega
    apply le_trans _ (Nat.mul_le_mul_left b ge)
    rw [root_sum hw, hw x hx xn, sum_Ico_succ_top hn,
      Nat.mul_add, Nat.mul_one, Finset.mul_sum, add_comm b]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro i hi
      obtain ⟨p,u⟩ := mem_Ico.mp hi
      split
      · next e => exact pairs i p u e.1 e.2
      · exact Nat.zero_le _
    · rw [last_leaf hn hw]
      split <;> omega
  · rw [count_fiber, sum_eq_zero]
    · exact Nat.zero_le _
    intro i hi
    obtain ⟨p,u⟩ := mem_Ico.mp hi
    have := link p
    exact if_neg (by omega)

/-- The even term repeats a value in the previous prefix. Its rank is at least two.
This observation was also used in the proof of A364969.R1.H1. -/
lemma rank_two {i : ℕ} (hi : 3 ≤ i) (odd : i % 2 = 1) : 2 ≤ a i := by
  obtain ⟨u, rfl⟩ : ∃ u, i = u+1+1 := ⟨i-2, by omega⟩
  have h : a (u+1) ∈ pre u := by
    rw [read_even (by omega) (by omega)]
    exact prefix_member (link (by omega : 1 ≤ u)).1 (link (by omega : 1 ≤ u)).2
  have hp := List.count_pos_iff.mpr h
  rw [odd_rank (by omega) odd, rank_step, if_pos rfl]
  omega

lemma different {i : ℕ} (hi : 3 ≤ i) (odd : i % 2 = 1) :
    a (i+1) ≠ a i := by
  have := rank_two hi odd
  have := bounds (a i) (by omega)
  rw [read_even (by omega) (by omega)]
  omega

/-- From the first six entries onward no label occupies more than half an even prefix. -/
lemma at_most_half (t x : ℕ) : (pre (2*(t+3))).count x ≤ t+3 := by
  induction t with
  | zero =>
    rw [show pre (2*(0+3)) = [1,1,2,1,3,2] by decide]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  | succ t ih =>
    have d := different (show 3 ≤ 2*(t+3)+1 by omega) (by omega)
    rw [show 2*(t.succ+3) = 2*(t+3)+1+1 by omega, rank_step, rank_step]
    split_ifs <;> omega

/-- Only the labels 3 and 5 require an allowance below four. -/
lemma lookup_half {x : ℕ} (hx : 3 ≤ x) (h3 : x ≠ 3) (h5 : x ≠ 5) :
    2*a x ≤ x := by
  by_cases ev : x % 2 = 0
  · have four : a 4 = 1 := by decide
    by_cases e : x = 4
    · rw [e, four]
      decide
    obtain ⟨t,rfl|rfl⟩ : ∃ t, x = 2*(t+3)+1+1 ∨ x = 6 := ⟨x/2-4, by omega⟩
    · rw [read_even (by omega) (by omega)]
      have h := link (by omega : 1 ≤ 2*(t+3)+1)
      have l := link h.1
      have c := at_most_half t (a (2*(t+3)))
      rw [← odd_rank (by omega) (by omega)] at c
      omega
    · have six : a 6 = 2 := by decide
      omega
  · obtain ⟨t,rfl⟩ : ∃ t, x = 2*(t+3)+1 := ⟨x/2-3, by omega⟩
    rw [odd_rank (by omega) (by omega)]
    have := at_most_half t (a (2*(t+3)))
    omega

/-- Uniqueness on the prefix. A disagreement at j would require a disagreement
at some child of j and hence at a strictly larger position. -/
lemma unique_weights {n : ℕ} {w v : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (hv : ∀ j, 1 ≤ j → j ≤ n →
      v j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then v (i+1) else 0) :
    ∀ j, 1 ≤ j → j ≤ n → w j = v j := by
  suffices h : ∀ d j, 1 ≤ j → j ≤ n → n < j+d → w j = v j from
    fun j p q => h n j p q (by omega)
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro j hp hq hd
    rw [hw j hp hq, hv j hp hq]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro i hi
    obtain ⟨il, iu⟩ := mem_Ico.mp hi
    have := link il
    split
    · exact ih (i+1) (by omega) (by omega) (by omega)
    · rfl

/-- An odd last position adds a new root without changing the earlier subtrees. -/
lemma previous_table {n : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) (odd : n % 2 = 1) :
    ∀ j, 1 ≤ j → j ≤ n-1 →
      w j = 1 + ∑ i ∈ Ico 1 (n-1), if i % 2 = 1 ∧ a i = j then w (i+1) else 0 := by
  intro j hp hj
  rw [hw j hp (by omega)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [sum_Ico_succ_top (show 1 ≤ m by omega), Nat.succ_sub_one]
  simp [show m % 2 = 0 by omega]

/-- The two labels with less than a factor of four to spare. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : ℕ → ℕ), n % 2 = 0 → (∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) →
    ∀ i, 1 ≤ i → i < n → i % 2 = 1 → (a i = 3 ∨ a i = 5) → w i ≤ 2*w (i+1)

/-- An adjacent subtree bound for the other labels. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : ℕ → ℕ), n % 2 = 0 → (∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) →
    ∀ i, 1 ≤ i → i < n → i % 2 = 1 → 3 ≤ a i → a i ≠ 3 → a i ≠ 5 → w i ≤ 4*w (i+1)

/-- Under the local comparisons the inequality holds on every prefix, including
the prefixes before x has appeared x² times. -/
theorem all_prefixes (small : H1) (other : H2) (n x : ℕ) (hx : 3 ≤ x) :
    a x ^ 2 * (pre n).count x ≤ x ^ 2 * (pre n).count (a x) := by
  obtain ⟨w, hw⟩ := weights n
  obtain ⟨m, me, hm, step⟩ : ∃ m, m % 2 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ m →
        w j = 1 + ∑ i ∈ Ico 1 m, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) ∧
        ∀ i, i < n → i % 2 = 1 → i < m := by
    by_cases ev : n % 2 = 0
    · exact ⟨n, ev, hw, by intros; omega⟩
    · exact ⟨n-1, by omega, previous_table hw (by omega), by intros; omega⟩
  suffices ∃ b, a x ^ 2 * b ≤ x ^ 2 ∧ (pre n).count x ≤ b * (pre n).count (a x) by
    obtain ⟨b, coeff, count⟩ := this
    exact (Nat.mul_le_mul_left (a x ^ 2) count).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ coeff)
  by_cases h : x = 3 ∨ x = 5
  · refine ⟨2, ?_, pair_transfer (by omega) (by decide) hw ?_⟩
    · rcases h with rfl | rfl <;> decide
    · intro i p u hi eq
      exact small m w me hm i p (step i u hi) hi (eq.symm ▸ h)
  · obtain ⟨h3,h5⟩ := not_or.mp h
    refine ⟨4, ?_, pair_transfer (by omega) (by decide) hw ?_⟩
    · have half := lookup_half hx h3 h5
      nlinarith only [Nat.mul_le_mul half half]
    · intro i p u hi eq
      exact other m w me hm i p (step i u hi) hi (by omega) (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1_H1_R2.H2 := by
  intro h₁ h₂ n x hx _
  exact all_prefixes h₁ h₂ n x hx

end OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R1
