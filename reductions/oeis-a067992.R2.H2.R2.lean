import OMAReductions.R_oeis_a067992_R2

-- Reduction oeis-a067992.R2.H2.R2 of step oeis-a067992.R2.H2
-- Credit: @GTXFerrari

/-!
Consider the walk starting at 1 that takes the least fresh coprime neighbor.
Edges are unordered and the loop at 1 is allowed. Neither estimate below uses
rational ratios, divisibility by a proposed gcd, or the original sequence.

At time n, compare the triangle already covered by the walk with the next
edge. Scaling an uncovered primitive pair by even the smallest multiplier
would take its endpoint sum outside the strict bound on the next move.
Thus the two estimates would actually suffice in both directions, for every
multiplier. The proof of that stronger implication is included.

The ordered-edge argument uses the primitive uniqueness and scaling lemmas
from @LDJAI's R2. See also the greedy walk formulation of A067992.R4 and
@para1lel's discussion of departure thresholds in note 1026652.
-/

namespace OMA.R_oeis_a067992_R2_H2_R2

open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2

/-- Every positive coprime pair strictly inside the smaller triangle has
already occurred in one of the two orientations. -/
def H1 : Prop :=
  ∀ (w : ℕ → ℕ) (n : ℕ), w 0 = 1 → (∀ i ≤ n, 0 < w i) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1)) ∧
      ∀ t, 0 < t → t ≤ w (i+1) → Nat.Coprime (w i) t →
        ((∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) ↔
          t < w (i+1))) →
    ∀ u v : ℕ, 0 < u → 0 < v → Nat.Coprime u v → (u+v)^2 < 4*(n+1) →
      ∃ j < n, (w j = u ∧ w (j+1) = v) ∨ (w j = v ∧ w (j+1) = u)

/-- There is still an unused coprime neighbor at the current vertex
strictly inside the larger triangle. -/
def H2 : Prop :=
  ∀ (w : ℕ → ℕ) (n : ℕ), w 0 = 1 → (∀ i ≤ n, 0 < w i) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1)) ∧
      ∀ t, 0 < t → t ≤ w (i+1) → Nat.Coprime (w i) t →
        ((∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) ↔
          t < w (i+1))) →
    ∃ t : ℕ, 0 < t ∧ Nat.Coprime (w n) t ∧ (w n + t)^2 < 16*(n+1) ∧
      ¬ ∃ j < n, (w j = w n ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w n)

lemma occurs_iff {a : ℕ → ℕ}
    (g : a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)
    {n : ℕ} (prim : ∀ j < n, Nat.Coprime (a j) (a (j+1)))
    {t : ℕ} (ht : 0 < t) (hc : Nat.Coprime (a n) t) :
    (∃ j < n, (a j = a n ∧ a (j+1) = t) ∨ (a j = t ∧ a (j+1) = a n)) ↔
      ¬ Admissible a (n+1) t := by
  constructor
  · rintro ⟨j,hj,hj'⟩ fresh
    apply fresh (j+1) (by omega) (by omega)
    rw [Nat.add_one_sub_one, Nat.add_one_sub_one]
    rcases hj' with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx,hy]
    · rw [hx,hy,ratio_symm]
  · intro h
    obtain ⟨k,hk,hlt,e⟩ := collision h
    cases k with
    | zero => omega
    | succ j =>
      have hj : j < n := by omega
      simp only [Nat.add_one_sub_one] at e
      have eq : ratio (a j) (a (j+1)) = ratio (a n) t :=
        (ratio_symm _ _).trans (e.trans (ratio_symm _ _))
      exact ⟨j,hj,primitive_unique (positive g _) (positive g _) (positive g _) ht
        (prim j hj) hc eq⟩

lemma prefix_walk {a : ℕ → ℕ}
    (g : a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)
    {n : ℕ} (prim : ∀ j < n, Nat.Coprime (a j) (a (j+1))) :
    ∀ i < n, Nat.Coprime (a i) (a (i+1)) ∧
      ∀ t, 0 < t → t ≤ a (i+1) → Nat.Coprime (a i) t →
        ((∃ j < i, (a j = a i ∧ a (j+1) = t) ∨ (a j = t ∧ a (j+1) = a i)) ↔
          t < a (i+1)) := by
  intro i hi
  refine ⟨prim i hi, ?_⟩
  intro t ht le hc
  rw [occurs_iff g (fun j hj => prim j (hj.trans hi)) ht hc]
  have r := g.2 (i+1) (by omega)
  exact ⟨fun h => lt_of_le_of_ne le (fun e => h (e.symm ▸ r.2.1)), r.2.2 t ht⟩

/-- The smaller triangle contains the reduced endpoints of any forbidden
step, even if the step is descending or an integer multiple. -/
lemma reduced_bound (cover : H1) {a : ℕ → ℕ}
    (g : a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)
    {n : ℕ} (prim : ∀ j < n, Nat.Coprime (a j) (a (j+1)))
    {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d)
    (co : Nat.Coprime u v) (ex : a n = d*u) (ey : a (n+1) = d*v) :
    4*(n+1) ≤ (u+v)^2 := by
  by_contra! small
  obtain ⟨j,hj,edge⟩ := cover a n g.1 (fun i _ => positive g i)
    (prefix_walk g prim) u v hu hv co small
  apply (g.2 (n+1) (by omega)).2.1 (j+1) (by omega) (by omega)
  rw [Nat.add_one_sub_one, Nat.add_one_sub_one, ex, ey, ratio_scale d v u hd]
  rcases edge with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy]
  · rw [hx,hy,ratio_symm]

lemma next_bound (room : H2) {a : ℕ → ℕ}
    (g : a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)
    {n : ℕ} (prim : ∀ j < n, Nat.Coprime (a j) (a (j+1))) :
    (a n + a (n+1))^2 < 16*(n+1) := by
  obtain ⟨t,ht,hc,small,unused⟩ := room a n g.1 (fun i _ => positive g i)
    (prefix_walk g prim)
  have le : a (n+1) ≤ t := by
    by_contra! lt
    exact unused ((occurs_iff g prim ht hc).mpr ((g.2 _ (by omega : 0 < n+1)).2.2 t ht lt))
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_left le _) 2) small

/-- The bounds suffice for every adjacent pair in the original sequence. -/
theorem all_coprime (cover : H1) (room : H2) {a : ℕ → ℕ}
    (g : a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)
    (n : ℕ) : Nat.Coprime (a n) (a (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n prim =>
    let d := Nat.gcd (a n) (a (n+1))
    let u := a n / d
    let v := a (n+1) / d
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (positive g n)
    have ex : a n = d*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have ey : a (n+1) = d*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hu : 0 < u := Nat.pos_of_mul_pos_left (ex ▸ positive g n : 0 < d*u)
    have hv : 0 < v := Nat.pos_of_mul_pos_left (ey ▸ positive g (n+1) : 0 < d*v)
    have low := reduced_bound cover g prim hu hv hd (Nat.coprime_div_gcd_div_gcd hd) ex ey
    have high := next_bound room g prim
    change d = 1
    by_contra h
    have dbl : 2 * (u+v) ≤ a n + a (n+1) := by
      rw [ex,ey,← Nat.mul_add]
      exact Nat.mul_le_mul_right _ (by omega)
    have lower := Nat.pow_le_pow_left dbl 2
    rw [mul_pow] at lower
    omega

theorem main : H1 → H2 → OMA.R_oeis_a067992_R2.H2 := by
  intro cover room a n h0 rule _ _ _ _ _
  have co := all_coprime cover room ⟨h0,rule⟩ n
  simp [show Nat.gcd (a n) (a (n+1)) = 1 from co]

end OMA.R_oeis_a067992_R2_H2_R2
