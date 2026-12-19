import OMAReductions.R_oeis_a380415_R2

-- Reduction oeis-a380415.R2.H2.R1 of step oeis-a380415.R2.H2
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a380415_R2_H2_R1
open OMA.S_oeis_a380415

-- Each of eight blocks at scale p uses the same cuts for all its horizons.
-- At descending cut h-t, delete matches to the 16-layer tail. Taking a
-- finite image merges states that have acquired the same continuation.
-- H1 asks for at most one unmatched value just before the final deletion.
def H1 : Prop :=
    ∀ p q : ℕ, 8 ≤ q → q < 16 →
    let w := 50*2^p
    let m := q*w
    let r := m+w-1
    let h := m-17
    let d := h - max 304 ((r+1)/2)
    let T := fun n b : ℕ => nest (((List.range n).drop b).map (fun i : ℕ => 2*i+1))
    let target := fun t => T (h-t+16) (h-t)
    let nextVal := fun t x : ℕ => (2*(h-(t+1))+1+x).totient
    let S := Nat.rec (motive := fun _ => Finset ℕ)
      ((Finset.Icc m r).image (fun n => T n h))
      (fun t s => (s.erase (target t)).image (nextVal t))
    (S d).card ≤ 1

-- At the FIRST singleton there is one scalar trajectory left to test.
-- The index k=0 is allowed, so the singleton can match immediately.
def H2 : Prop :=
    ∀ p q : ℕ, 8 ≤ q → q < 16 →
    let w := 50*2^p
    let m := q*w
    let r := m+w-1
    let h := m-17
    let d := h - max 304 ((r+1)/2)
    let T := fun n b : ℕ => nest (((List.range n).drop b).map (fun i : ℕ => 2*i+1))
    let target := fun t => T (h-t+16) (h-t)
    let nextVal := fun t x : ℕ => (2*(h-(t+1))+1+x).totient
    let S := Nat.rec (motive := fun _ => Finset ℕ)
      ((Finset.Icc m r).image (fun n => T n h))
      (fun t s => (s.erase (target t)).image (nextVal t))
    ∀ t ≤ d, (∀ i < t, 1 < (S i).card) →
    ∀ z : ℕ → ℕ, S t = {z 0} → (∀ k, z (k+1) = nextVal (t+k) (z k)) →
    ∃ k, t+k ≤ d ∧ z k = target (t+k)

/-- A path that avoids the distinguished values remains in the evolving set. -/
private theorem remains {α : Type*} [DecidableEq α] (S : ℕ → Finset α)
    (a : ℕ → α) (f : ℕ → α → α)
    (step : ∀ t, S (t+1) = ((S t).erase (a t)).image (f t))
    (t : ℕ) (z : ℕ → α) (hz : z 0 ∈ S t) (k : ℕ)
    (advance : ∀ i < k, z (i+1) = f (t+i) (z i))
    (avoid : ∀ i < k, z i ≠ a (t+i)) : z k ∈ S (t+k) := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [← Nat.add_assoc, step, advance k (by omega)]
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
      ⟨avoid k (by omega), ih (fun i hi => advance i (by omega)) (fun i hi => avoid i (by omega))⟩)

/-- Exact decomposition of extinction into contraction to at most one state
and a return test for just the first singleton. No injectivity of the maps is required. -/
theorem extinction_iff {α : Type*} [DecidableEq α] (S : ℕ → Finset α)
    (a : ℕ → α) (f : ℕ → α → α)
    (step : ∀ t, S (t+1) = ((S t).erase (a t)).image (f t)) (d : ℕ) :
    S (d+1) = ∅ ↔
      (S d).card ≤ 1 ∧
      ∀ t ≤ d, (∀ i < t, 1 < (S i).card) →
        ∀ z : ℕ → α, S t = {z 0} → (∀ k, z (k+1) = f (t+k) (z k)) →
        ∃ k, t+k ≤ d ∧ z k = a (t+k) := by
  constructor
  · intro he
    constructor
    · have eq (x) (hx : x ∈ S d) : x = a d := by
        by_contra h
        have m : f d x ∈ S (d+1) := by
          rw [step]
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,hx⟩)
        simp [he] at m
      exact Finset.card_le_one.mpr fun x hx y hy => (eq x hx).trans (eq y hy).symm
    · intro t ht _ z hz advance
      by_contra! h
      have m := remains S a f step t z (by simp [hz]) (d+1-t)
        (fun k _ => advance k) (fun k hk => h k (by omega))
      rw [show t+(d+1-t) = d+1 by omega, he] at m
      exact Finset.notMem_empty _ m
  · rintro ⟨small,hit⟩
    classical
    have ex : ∃ t, (S t).card ≤ 1 := ⟨d,small⟩
    let t := Nat.find ex
    have ht : t ≤ d := Nat.find_min' ex small
    have prior : ∀ i < t, 1 < (S i).card :=
      fun _ hi => lt_of_not_ge (Nat.find_min ex hi)
    have stays (i) (h : S i = ∅) (j) (le : i ≤ j) : S j = ∅ := by
      induction j, le using Nat.le_induction with
      | base => exact h
      | succ j _ ih => rw [step, ih]; simp
    by_cases h : S t = ∅
    · exact stays t h _ (by omega)
    have one : (S t).card = 1 :=
      le_antisymm (Nat.find_spec ex) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp one
    let z := Nat.rec (motive := fun _ => α) v (fun k x => f (t+k) x)
    have advance (k : ℕ) : z (k+1) = f (t+k) (z k) := rfl
    obtain ⟨k,hk,ha⟩ := hit t ht prior z hv advance
    have sub (k : ℕ) : S (t+k) ⊆ {z k} := by
      induction k with
      | zero => exact le_of_eq hv
      | succ k ih =>
        rw [← Nat.add_assoc, step, advance]
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_singleton.mp (ih (Finset.mem_erase.mp hx).2)]
        exact Finset.mem_singleton_self _
    apply stays (t+k+1) _ _ (by omega)
    rw [step]
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨x,hx,_⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_erase.mp hx).1 ((Finset.mem_singleton.mp
      (sub k (Finset.mem_erase.mp hx).2)).trans ha)

/-- Dyadic bands of horizons, each split into eight equal intervals. -/
private theorem band (n : ℕ) (hn : 400 ≤ n) :
    ∃ p q : ℕ, 8 ≤ q ∧ q < 16 ∧
      q*(50*2^p) ≤ n ∧ n ≤ q*(50*2^p) + 50*2^p - 1 := by
  let p := (n/400).log2
  let w := 50*2^p
  have pos : 0 < w := by unfold w; positivity
  have pow : 2^p ≤ n/400 := (Nat.le_log2 (by omega : n/400 ≠ 0)).mp le_rfl
  have up : n/400 < 2^p * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  have left : 8*w ≤ n := by unfold w; omega
  have right : n < 16*w := by unfold w; omega
  refine ⟨p,n/w,(Nat.le_div_iff_mul_le pos).mpr left,(Nat.div_lt_iff_lt_mul pos).mpr right,
    Nat.div_mul_le_self n w,?_⟩
  have b := Nat.lt_mul_div_succ n pos
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w] at b
  change n ≤ n/w*w+w-1
  omega

/-- One more outer layer of the odd-argument nesting. -/
private theorem one_layer {b n : ℕ} (h : b < n) :
    nest (((List.range n).drop b).map (fun i : ℕ => 2*i+1)) =
    (2*b+1 + nest (((List.range n).drop (b+1)).map (fun i : ℕ => 2*i+1))).totient := by
  rw [List.drop_eq_getElem_cons (show b < (List.range n).length by simpa using h),
    List.getElem_range, List.map_cons, nest]

theorem main : H1 → H2 → OMA.R_oeis_a380415_R2.H2 := by
  intro contract single n hn
  obtain ⟨p,q,hq,hq',left,right⟩ := band n hn
  let w := 50*2^p
  let m := q*w
  let r := m+w-1
  let h := m-17
  let d := h - max 304 ((r+1)/2)
  let T := fun n b : ℕ => nest (((List.range n).drop b).map (fun i : ℕ => 2*i+1))
  let target := fun t => T (h-t+16) (h-t)
  let nextVal := fun t x : ℕ => (2*(h-(t+1))+1+x).totient
  let S := Nat.rec (motive := fun _ => Finset ℕ)
    ((Finset.Icc m r).image (fun n => T n h))
    (fun t s => (s.erase (target t)).image (nextVal t))
  change m ≤ n at left
  change n ≤ r at right
  have hw : 50 ≤ w := Nat.le_mul_of_pos_right 50 (by positivity)
  have big : 8*w ≤ m := Nat.mul_le_mul_right w hq
  have lo : max 304 ((r+1)/2) ≤ h := by unfold h r; omega
  have high : h < n := by unfold h; omega
  have low : d < h := by unfold d; omega
  have bounds (i : ℕ) (hi : i ≤ d) :
      320 ≤ h-i+16 ∧ h-i+16 < n ∧ n ≤ 2*(h-i) := by
    have cut : max 304 ((r+1)/2) ≤ h-i := by unfold d at hi; omega
    have upper : h+16 < n := by unfold h; omega
    omega
  have step (t) : S (t+1) = ((S t).erase (target t)).image (nextVal t) := rfl
  have empty : S (d+1) = ∅ := (extinction_iff S target nextVal step d).mpr
    ⟨contract p q hq hq', single p q hq hq'⟩
  let z := fun i : ℕ => T n (h-i)
  have initial : z 0 ∈ S 0 := Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨left,right⟩)
  have tr (i : ℕ) (hi : i < d+1) : z (i+1) = nextVal (0+i) (z i) := by
    simp only [zero_add, z, nextVal]
    have hb : h-(i+1) < n := by omega
    have eq : T n (h-(i+1)) = (2*(h-(i+1))+1+T n (h-(i+1)+1)).totient :=
      one_layer hb
    rw [show h-(i+1)+1 = h-i by omega] at eq
    exact eq
  by_contra fail
  have avoid (i : ℕ) (hi : i < d+1) : z i ≠ target (0+i) := by
    intro hit
    rw [zero_add] at hit
    obtain ⟨a,b,c⟩ := bounds i (by omega)
    exact fail ⟨h-i,a,b,c,hit⟩
  have bad := remains S target nextVal step 0 z initial (d+1) tr avoid
  rw [zero_add, empty] at bad
  exact Finset.notMem_empty _ bad

end OMA.R_oeis_a380415_R2_H2_R1
