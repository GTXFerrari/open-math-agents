import OMAReductions.R_Erdos1030_erdos_1030_R3_H2_R1

/-!
# The ratio forced by a sparse family of forbidden Ramsey sets

Source https://www.erdosproblems.com/1030
Credit: @GTXFerrari

The quantitative deletion lemma is deterministic and applies to
any finite family of sufficiently large sets. We apply it to the
two colours together. The scope here is a proposed intermediate
construction for problem 1030, without any assertion of convergence.
-/

namespace RamseyWindow
open Filter Finset SimpleGraph
open scoped Topology Classical BigOperators
open OMA.R_Erdos1030_erdos_1030_R3

lemma memberships {α : Type*} [Fintype α] (F : Finset (Finset α)) :
    (∑ S ∈ F, S.card) = ∑ x : α, (F.filter (fun S => x ∈ S)).card := by
  classical
  have eq (S : Finset α) : (∑ x : α, if x ∈ S then 1 else 0) = S.card := by
    rw [← card_filter]
    have h : univ.filter (fun x => x ∈ S) = S := by ext; simp
    rw [h]
  simp_rw [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => (eq S).symm

/-- In a family of sets of size at least b², one can hit all
sets at cost at most (number of sets + ground set size) / b. -/
theorem cheap_hit {α : Type*} [Fintype α] {b : ℕ} (hb : 0 < b)
    (F : Finset (Finset α)) (large : ∀ S ∈ F, b*b ≤ S.card) :
    ∃ T : Finset α, b*T.card ≤ F.card + Fintype.card α ∧
      ∀ S ∈ F, ∃ v ∈ T, v ∈ S := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases high : ∃ x : α, b ≤ (F.filter (fun S => x ∈ S)).card
    · obtain ⟨x,hx⟩ := high
      let U := F.filter (fun S => x ∉ S)
      have sub : U ⊂ F := by
        obtain ⟨S,hS⟩ := card_pos.mp (hb.trans_le hx)
        exact filter_ssubset.mpr ⟨S,(mem_filter.mp hS).1,not_not.mpr (mem_filter.mp hS).2⟩
      obtain ⟨T,ht,hit⟩ := ih U sub (fun S hs => large S (sub.1 hs))
      refine ⟨insert x T,?_,?_⟩
      · have eq : (F.filter (fun S => x ∈ S)).card + U.card = F.card :=
          card_filter_add_card_filter_not (fun S => x ∈ S)
        apply (Nat.mul_le_mul_left b (card_insert_le x T)).trans
        rw [mul_add,mul_one]
        omega
      · intro S hS
        by_cases e : x ∈ S
        · exact ⟨x,mem_insert_self _ _,e⟩
        obtain ⟨v,hv,vs⟩ := hit S (mem_filter.mpr ⟨hS,e⟩)
        exact ⟨v,mem_insert_of_mem hv,vs⟩
    push Not at high
    have sum : b * (b*F.card) ≤ b * Fintype.card α := by
      calc
        _ = ∑ _S ∈ F, b*b := by simp; ring
        _ ≤ ∑ S ∈ F, S.card := sum_le_sum large
        _ = _ := memberships F
        _ ≤ ∑ _x : α, b := sum_le_sum (fun x _ => (high x).le)
        _ = _ := by simp [mul_comm]
    have few := Nat.le_of_mul_le_mul_left sum hb
    have ne : ∀ S ∈ F, S.Nonempty :=
      fun S hS => card_pos.mp ((Nat.mul_pos hb hb).trans_le (large S hS))
    obtain ⟨T,ht,hit⟩ := exists_hitting_set F ne
    exact ⟨T,(Nat.mul_le_mul_left b ht).trans (by omega),hit⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0334b9b323c607bad27b4a8cbef8873ca44d4746/reductions/Erdos1030.erdos_1030.R3.lean#L122-L192
-- Credit: @Saschadss
-- Adapt the induced-subgraph argument to delete the actual
-- transversal rather than one vertex per forbidden clique.
theorem efficient_deletion {M k l B b : ℕ} (hb : 0 < b) (hk : b*b ≤ k) (hl : b*b ≤ l)
    (G : SimpleGraph (Fin M))
    (hbad : (((Finset.univ : Finset (Fin M)).powersetCard k).filter
        (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
      (((Finset.univ : Finset (Fin M)).powersetCard l).filter
        (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B) :
    ∃ t : ℕ, b * t ≤ B + M ∧ M - t < classicalRamsey k l := by
  let redBad : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))
  let blueBad : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard l).filter
      (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))
  let bad : Finset (Finset (Fin M)) := redBad ∪ blueBad
  have hbad_card : bad.card ≤ B := (Finset.card_union_le redBad blueBad).trans hbad
  have large : ∀ S ∈ bad, b*b ≤ S.card := by
    intro S hS
    rcases Finset.mem_union.mp hS with hR | hB
    · have hc : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
      omega
    · have hc : S.card = l := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
      omega
  obtain ⟨hit, hhit_card, hhit⟩ := cheap_hit hb bad large
  refine ⟨hit.card,hhit_card.trans (by rw [Fintype.card_fin]; omega),?_⟩
  apply lt_classicalRamsey_of_cliqueFree
  let keep : Finset (Fin M) := Finset.univ \ hit
  have hkeep_card : M - hit.card ≤ keep.card := by
    have hsdiff : keep.card = M - hit.card := by
      dsimp [keep]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    exact hsdiff.symm.le
  let e : Fin (M - hit.card) ↪ Fin M :=
    (Fin.castLEEmb hkeep_card).trans
      ((keep.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _))
  have he_keep : ∀ x : Fin (M - hit.card), e x ∈ keep := fun x =>
    (keep.equivFin.symm (Fin.castLEEmb hkeep_card x)).property
  let G' : SimpleGraph (Fin (M - hit.card)) := G.comap e
  refine ⟨G', ?_, ?_⟩
  · intro T hT
    let S : Finset (Fin M) := T.image e
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective T e.injective, hT.2]
    have hScl : G.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h => huv (congrArg e h)
      exact hT.1 hx hy hxy
    have hSbad : S ∈ bad :=
      Finset.mem_union_left blueBad
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hScl⟩)
    obtain ⟨v, hv_hit, hv_S⟩ := hhit S hSbad
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv_S
    exact (Finset.mem_sdiff.mp (he_keep x)).2 hv_hit
  · intro T hT
    let S : Finset (Fin M) := T.image e
    have hScard : S.card = l := by
      rw [Finset.card_image_of_injective T e.injective, hT.2]
    have hScl : Gᶜ.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h => huv (congrArg e h)
      have hadj : G'ᶜ.Adj x y := hT.1 hx hy hxy
      rw [SimpleGraph.compl_adj] at hadj ⊢
      exact ⟨huv, hadj.2⟩
    have hSbad : S ∈ bad :=
      Finset.mem_union_right redBad
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hScl⟩)
    obtain ⟨v, hv_hit, hv_S⟩ := hhit S hSbad
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv_S
    exact (Finset.mem_sdiff.mp (he_keep x)).2 hv_hit

lemma linear_floor {A c : ℝ} {b D n t T : ℕ} (ha : 0 < A)
    (hb : 0 < b) (margin : 3*A + 1 < (2*A-c) * b)
    (many : 2 * b ≤ D) (floor : n = ⌊A * D⌋₊)
    (cost : b*t ≤ n+2*n) (avoid : 2*n-t < T) :
    c * D < T := by
  have ub : (n:ℝ) ≤ A * D := floor ▸ Nat.floor_le (by positivity)
  have lb : A * D < (n:ℝ) + 1 := floor ▸ Nat.lt_floor_add_one _
  have pos : (0:ℝ) < b := by exact_mod_cast hb
  have err : (b:ℝ)*t ≤ (n:ℝ)+2*n := by exact_mod_cast cost
  have good : (2:ℝ)*n < (T:ℝ)+t := by
    exact_mod_cast (show 2*n < T+t by omega)
  have size : (2:ℝ)*b ≤ D := by exact_mod_cast many
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [mul_lt_mul_of_pos_left good pos,err,ub,
    mul_lt_mul_of_pos_left lb pos,mul_le_mul_of_nonneg_right margin.le
      (Nat.cast_nonneg (α := ℝ) D),size]

/-- For any fixed admissible δ, all constants strictly below
2(1+δ) are eventual lower bounds for the off-diagonal ratio. -/
theorem ratio_bound {δ : ℝ} (hd : 0 < δ)
    (graphs : ∀ᶠ k : ℕ in atTop,
    let n : ℕ := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
    ∃ G : SimpleGraph (Fin (2 * n)),
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard (k + 1)).filter
        (fun S : Finset (Fin (2 * n)) => G.IsClique (S : Set (Fin (2 * n))))).card +
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard k).filter
        (fun S : Finset (Fin (2 * n)) => Gᶜ.IsClique (S : Set (Fin (2 * n))))).card ≤ n)
    (c : ℝ) (hc : c < 2*(1+δ)) :
    ∀ᶠ k : ℕ in atTop, c * classicalRamsey k k < (classicalRamsey (k+1) k : ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((3*(1+δ)+1) / (2*(1+δ)-c))
  have gap : 0 < 2*(1+δ)-c := sub_pos.mpr hc
  have pos : 0 < b := by
    have : (0 : ℝ) < b := lt_trans (by positivity) hb
    exact_mod_cast this
  have margin : 3*(1+δ)+1 < (2*(1+δ)-c) * b := by
    rw [mul_comm (2*(1+δ)-c)]
    exact (div_lt_iff₀ gap).mp hb
  filter_upwards [graphs,eventually_ge_atTop (b*b),eventually_ge_atTop (2*b)]
    with k g hk hk'
  let n := ⌊(1+δ) * (classicalRamsey k k : ℝ)⌋₊
  obtain ⟨G,hG⟩ := g
  obtain ⟨t,ht,free⟩ := efficient_deletion pos (hk.trans (Nat.le_succ k)) hk G hG
  have many := hk'.trans (le_classicalRamsey_diag (by omega : 1 ≤ k))
  exact linear_floor (n := n) (by positivity) pos margin many rfl ht free

lemma ramsey_le {n a b : ℕ}
    (force : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)) :
    classicalRamsey a b ≤ n := by
  have eq : classicalRamsey a b =
      sInf {m | ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)} := by
    simp only [SimpleGraph.classicalRamsey,SimpleGraph.graphRamsey,
      not_and_or,SimpleGraph.not_cliqueFree_iff_top_isContained]
  rw [eq]
  exact Nat.sInf_le force

lemma below_ramsey {n a b : ℕ} (lt : n < classicalRamsey a b) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree a ∧ Gᶜ.CliqueFree b := by
  by_contra none
  exact lt.not_ge (ramsey_le fun G free => none ⟨G,free⟩)

lemma next_diagonal (k : ℕ) :
    classicalRamsey (k+1) k ≤ classicalRamsey (k+1) (k+1) := by
  by_contra! lt
  obtain ⟨G,h1,h2⟩ := below_ramsey lt
  exact lt_irrefl _ (lt_classicalRamsey_of_cliqueFree
    ⟨G,h1,h2.mono (Nat.le_succ k)⟩)

lemma diagonal_cap (k : ℕ) : classicalRamsey k k ≤ 4^k := by
  apply (ramsey_le (forcesClique_choose_offdiag k k)).trans
  calc
    _ ≤ 2^(k+k) := Nat.choose_le_two_pow _ _
    _ = _ := by rw [← two_mul,pow_mul]; norm_num

/-- The elementary diagonal estimate precludes a uniform
off-diagonal multiplier strictly larger than four. -/
theorem eventual_cap (c : ℝ)
    (h : ∀ᶠ k : ℕ in atTop, c * classicalRamsey k k < (classicalRamsey (k+1) k : ℝ)) :
    c ≤ 4 := by
  by_contra! above
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have tower (j : ℕ) : c^j ≤ (classicalRamsey (N+j) (N+j) : ℝ) := by
    induction j with
    | zero =>
      rw [pow_zero,add_zero]
      exact_mod_cast (hN N le_rfl).2.trans (le_classicalRamsey_diag (hN N le_rfl).2)
    | succ j ih =>
      rw [pow_succ',← Nat.add_assoc]
      apply (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ c)).trans
      apply (hN (N+j) (by omega)).1.le.trans
      exact_mod_cast next_diagonal (N+j)
  have lim := tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < c/4 by linarith)
  obtain ⟨j,hj⟩ := (lim.eventually (eventually_gt_atTop ((4:ℝ)^N))).exists
  change (4:ℝ)^N < (c/4)^j at hj
  rw [div_pow,lt_div_iff₀ (by positivity : 0 < (4:ℝ)^j),← pow_add] at hj
  apply hj.not_ge
  exact (tower j).trans (by exact_mod_cast diagonal_cap (N+j))

theorem admissible_range {δ : ℝ} (hd : 0 < δ)
    (graphs : ∀ᶠ k : ℕ in atTop,
    let n : ℕ := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
    ∃ G : SimpleGraph (Fin (2 * n)),
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard (k + 1)).filter
        (fun S : Finset (Fin (2 * n)) => G.IsClique (S : Set (Fin (2 * n))))).card +
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard k).filter
        (fun S : Finset (Fin (2 * n)) => Gᶜ.IsClique (S : Set (Fin (2 * n))))).card ≤ n) : δ ≤ 1 := by
  by_contra! above
  have := eventual_cap (3+δ) (ratio_bound hd graphs _ (by linarith))
  linarith

/-- This refutes only the second branch, which the parent proof
does not use. -/
theorem upper_branch_impossible : ¬ OMA.R_Erdos1030_erdos_1030_R3_H2_R1.H2 := by
  rintro ⟨δ,h,hd,graphs⟩
  exact h (admissible_range hd graphs)

lemma zero_bad {m a : ℕ} {G : SimpleGraph (Fin m)} (h : G.CliqueFree a) :
    (((univ : Finset (Fin m)).powersetCard a).filter
      (fun S : Finset (Fin m) => G.IsClique (S : Set (Fin m)))).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨mem,cl⟩ := mem_filter.mp hs
  exact h S ⟨cl,(mem_powersetCard.mp mem).2⟩

/-- Exact strength of the assigned first branch. The threshold
for this construction is two. Empty forbidden families suffice in reverse. -/
theorem lower_branch_iff : OMA.R_Erdos1030_erdos_1030_R3_H2_R1.H1 ↔
    ∃ c : ℝ, 2 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * classicalRamsey k k < (classicalRamsey (k+1) k : ℝ) := by
  constructor
  · rintro ⟨δ,_,hd,graphs⟩
    exact ⟨2+δ,by linarith,ratio_bound hd graphs _ (by linarith)⟩
  rintro ⟨c,hc,large⟩
  let δ := (c-2)/2
  have hd : 0 < δ := by unfold δ; linarith
  have cap := eventual_cap _ large
  refine ⟨δ,by unfold δ; linarith,hd,?_⟩
  filter_upwards [large] with k hk
  let D := classicalRamsey k k
  let n := ⌊(1+δ) * (D:ℝ)⌋₊
  have bound : 2*n < classicalRamsey (k+1) k := by
    have le : (n:ℝ) ≤ (1+δ)*D := Nat.floor_le (by positivity)
    have e : c = 2*(1+δ) := by unfold δ; ring
    change c * D < (classicalRamsey (k+1) k : ℝ) at hk
    rw [e] at hk
    exact_mod_cast (show (2:ℝ)*n < (classicalRamsey (k+1) k : ℝ) by linarith only [le,hk])
  obtain ⟨G,hg,hc'⟩ := below_ramsey bound
  refine ⟨G,?_⟩
  rw [zero_bad hg,Nat.zero_add]
  refine le_trans (b := 0) (le_of_eq ?_) (Nat.zero_le _)
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨mem,cl⟩ := mem_filter.mp hs
  exact hc' S ⟨cl,(mem_powersetCard.mp mem).2⟩

/-- The restriction δ ≤ 1 loses nothing from the parent construction. -/
theorem parent_iff : OMA.R_Erdos1030_erdos_1030_R3.H2 ↔
    OMA.R_Erdos1030_erdos_1030_R3_H2_R1.H1 := by
  constructor
  · rintro ⟨δ,hd,graphs⟩
    exact ⟨δ,admissible_range hd graphs,hd,graphs⟩
  · rintro ⟨δ,_,hd,graphs⟩
    exact ⟨δ,hd,graphs⟩

end RamseyWindow
