import RamseyWindow

/-!
# Implication for the two-colour Diagonal Conjecture

The inequality R(k+1,k−1) ≤ R(k,k) is the balanced two-colour
case of the Diagonal Conjecture (arXiv:1810.11386). The sparse
construction would force a uniform multiplicative violation for
every sufficiently large k. No truth value is assumed for DC.
-/

namespace RamseyWindow

open Filter Finset SimpleGraph
open scoped Classical

-- Credit: @Saschadss
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/Erdos1030.erdos_1030.R1.H2.R1.lean#L51-L58 (via LTS Wiki)
lemma isNClique_map_of_comap {α β : Type*} {G : SimpleGraph β} {r : ℕ}
    (ι : α ↪ β) {S : Finset α} (hS : (G.comap ι).IsNClique r S) :
    G.IsNClique r (S.map ι) := by
  refine ⟨?_, by rw [Finset.card_map, hS.2]⟩
  intro a ha b hb hab
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  exact hS.1 hx hy (fun h => hab (congrArg ι h))


lemma neighborhood_bound {m a b : ℕ} (G : SimpleGraph (Fin m)) (x : Fin m)
    [Fintype (G.neighborSet x)] (red : G.CliqueFree (a+1)) (blue : Gᶜ.CliqueFree b) :
    G.degree x < classicalRamsey a b := by
  let S := G.neighborFinset x
  let e : Fin S.card ↪ Fin m :=
    S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have adj (z : Fin S.card) : G.Adj x (e z) :=
    (G.mem_neighborFinset x _).mp (S.equivFin.symm z).property
  rw [← G.card_neighborFinset_eq_degree x]
  apply OMA.R_Erdos1030_erdos_1030_R3.lt_classicalRamsey_of_cliqueFree
  refine ⟨G.comap e,?_,blue.comap (SimpleGraph.Embedding.comap e G).complEquiv.isContained⟩
  intro T hT
  apply red (insert x (T.map e))
  apply (isNClique_map_of_comap e hT).insert
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_map.mp hz
  exact adj j

lemma recursion (k : ℕ) :
    classicalRamsey (k+2) (k+1) ≤ classicalRamsey (k+1) (k+1) +
      classicalRamsey (k+2) k := by
  apply ramsey_le
  rintro G ⟨red,blue⟩
  have h := OMA.R_Erdos1030_erdos_1030_R3.le_classicalRamsey_diag (show 1 ≤ k+1 by omega)
  let x : Fin (classicalRamsey (k+1) (k+1) + classicalRamsey (k+2) k) := ⟨0,by omega⟩
  have hr := neighborhood_bound G x red blue
  have hb := neighborhood_bound Gᶜ x blue (by simpa using red : Gᶜᶜ.CliqueFree (k+2))
  rw [G.degree_compl,Fintype.card_fin] at hb
  have flip : classicalRamsey k (k+2) ≤ classicalRamsey (k+2) k := by
    apply ramsey_le
    rintro H ⟨u,v⟩
    exact lt_irrefl _ (OMA.R_Erdos1030_erdos_1030_R3.lt_classicalRamsey_of_cliqueFree
      (k := k+2) (l := k) ⟨Hᶜ,v,by simpa using u⟩)
  omega

theorem diagonal_violation (h : OMA.R_Erdos1030_erdos_1030_R3_H2_R1.H1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
      (1+ε)*classicalRamsey k k < (classicalRamsey (k+1) (k-1) : ℝ) := by
  obtain ⟨c,hc,lower⟩ := lower_branch_iff.mp h
  refine ⟨c-2,by linarith,?_⟩
  filter_upwards [lower,eventually_ge_atTop 1] with k hk one
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have recast : (classicalRamsey (j+2) (j+1) : ℝ) ≤
      classicalRamsey (j+1) (j+1) + (classicalRamsey (j+2) j : ℝ) := by
    exact_mod_cast recursion j
  change (1+(c-2)) * (classicalRamsey (j+1) (j+1) : ℝ) < (classicalRamsey (j+2) j : ℝ)
  change c * (classicalRamsey (j+1) (j+1) : ℝ) < (classicalRamsey (j+2) (j+1) : ℝ) at hk
  linarith only [hk,recast]

theorem diagonal_obstruction
    (dc : ∃ᶠ k : ℕ in atTop, classicalRamsey (k+1) (k-1) ≤ classicalRamsey k k) :
    ¬ OMA.R_Erdos1030_erdos_1030_R3.H2 := by
  intro h
  obtain ⟨ε,he,event⟩ := diagonal_violation (parent_iff.mp h)
  obtain ⟨k,hk,lt⟩ := (dc.and_eventually event).exists
  have le : (classicalRamsey (k+1) (k-1) : ℝ) ≤ classicalRamsey k k := by exact_mod_cast hk
  have nn := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (classicalRamsey k k))
  linarith

end RamseyWindow
