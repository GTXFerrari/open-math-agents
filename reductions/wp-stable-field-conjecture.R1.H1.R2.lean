import OMAReductions.R_wp_stable_field_conjecture_R1

-- Reduction wp-stable-field-conjecture.R1.H1.R2 of step wp-stable-field-conjecture.R1.H1
-- Credit: @GTXFerrari

/-!
# Two tests on the original stable field in characteristic zero

A finite nontrivial Galois extension has a subextension of degree two or
of odd degree greater than one. Indeed, the Sylow 2-subgroup has odd index.
If this index is one, the group is a nontrivial 2-group and has a subgroup
of index two. The quadratic obstruction is exactly a missing square root.
Neither test requires stability to be transferred to any extension.
-/

namespace OMA.R_wp_stable_field_conjecture_R1_H1_R2

open OMA.S_wp_stable_field_conjecture Polynomial Module

/-- Surjectivity of squaring in the stable base field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], IsStableField K → ∀ x : K, IsSquare x

/-- A stable base field has no proper finite extension of odd degree. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L],
    IsStableField K → Odd (finrank K L) → finrank K L = 1

lemma subgroup_dichotomy (G : Type) [Group G] [Finite G] (h : Nat.card G ≠ 1) :
    ∃ H : Subgroup G, H.index = 2 ∨ (Odd H.index ∧ H.index ≠ 1) := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S : Subgroup G := P
  by_cases hs : S.index = 1
  · obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
    have order : Nat.card G = 2 ^ n := by
      rw [← S.card_mul_index, hs, mul_one]
      exact hn
    cases n with
    | zero => exact (h (by simpa using order)).elim
    | succ m =>
      rw [pow_succ] at order
      obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2
        (show 2 ^ m ∣ Nat.card G from ⟨2, order⟩)
      refine ⟨H, Or.inl (Nat.mul_left_cancel (show 0 < 2 ^ m by positivity) ?_)⟩
      rw [← hH, H.card_mul_index, hH, order]
  · have nd : ¬2 ∣ S.index := P.not_dvd_index
    exact ⟨S, Or.inr ⟨Nat.odd_iff.mpr (by omega), hs⟩⟩

lemma no_quadratic (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] (sq : ∀ x : K, IsSquare x) : finrank K L ≠ 2 := by
  intro h
  let _ : Algebra.IsQuadraticExtension K L := ⟨h⟩
  have roots : (primitiveRoots (finrank K L) K).Nonempty := by
    rw [h]
    exact ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr
      (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  have cyclic : IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) := ⟨inferInstance, inferInstance⟩
  obtain ⟨a, irr, _⟩ := ((isCyclic_tfae K L roots).out 0 1).mp cyclic
  rw [h] at irr
  obtain ⟨b, hb⟩ := sq a
  exact (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mp irr b
    (by rw [pow_two, ← hb])

lemma galois_trivial (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (sq : ∀ x : K, IsSquare x)
    (odd : ∀ E : IntermediateField K L, Odd (finrank K E) → finrank K E = 1) :
    finrank K L = 1 := by
  by_contra bad
  obtain ⟨H, hH⟩ := subgroup_dichotomy (L ≃ₐ[K] L)
    (by rwa [IsGalois.card_aut_eq_finrank])
  let E := IntermediateField.fixedField H
  have deg : finrank K E = H.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index L]
    exact congrArg Subgroup.index (IntermediateField.fixingSubgroup_fixedField H)
  rw [← deg] at hH
  rcases hH with two | ⟨ho, ne⟩
  · exact no_quadratic K E sq two
  · exact ne (odd E ho)

theorem main : H1 → H2 → OMA.R_wp_stable_field_conjecture_R1.H1 := by
  intro squares odd K _ _ stable
  apply IsAlgClosed.of_exists_root K
  intro f _ irr
  let L := f.SplittingField
  let _ : IsGalois K L := IsGalois.of_separable_splitting_field irr.separable
  have h := galois_trivial K L (squares K stable) (fun E => odd K E stable)
  obtain ⟨x, hx⟩ := (SplittingField.splits f).exists_eval_eq_zero
    (by rw [degree_map]; exact irr.degree_pos.ne')
  obtain ⟨y, hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 x
  refine ⟨y, (algebraMap K L).injective ?_⟩
  rw [map_zero, ← eval₂_at_apply, hy, ← eval_map]
  exact hx

end OMA.R_wp_stable_field_conjecture_R1_H1_R2
