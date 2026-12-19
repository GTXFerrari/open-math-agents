import OMAReductions.R_opg_diagonal_ramsey_numbers_R3

-- Reduction opg-diagonal-ramsey-numbers.R3.H1.R1 of step opg-diagonal-ramsey-numbers.R3.H1
-- Credit: @GTXFerrari

/-!
# From bounded local increments to uniform growth of diagonal Ramsey numbers

Write g(n) = log R(n,n). First sample the upper growth rate on powers of two.
Then, for a fixed sample d, ask only for *some* short step from each sufficiently
large n with slope at least g(d)/d minus the tolerance. The step may depend on n,
and both its bound and the starting threshold may grow arbitrarily fast with d.

Concatenate steps until the next would overshoot the desired length m.
Monotonicity bounds the cost of the uncovered end by a constant independent of
the starting point. Choosing the sample before m makes that cost negligible.
-/

open OMA.S_opg_diagonal_ramsey_numbers

namespace OMA.R_opg_diagonal_ramsey_numbers_R3_H1_R1

/-- Arbitrarily late dyadic samples capture the upper exponential rate. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ k ≥ K, ∃ M : ℕ, ∀ m ≥ M,
    Real.log (diagonalRamsey m : ℝ) ≤
      (Real.log (diagonalRamsey (2 ^ k) : ℝ) / (2 : ℝ) ^ k + δ) * m

/-- For each sufficiently late sample, local growth at its rate (up to δ)
is attainable within a bounded number of steps from every large start. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k ≥ K, ∃ B N : ℕ, ∀ n ≥ N,
    ∃ j : ℕ, 0 < j ∧ j ≤ B ∧
      Real.log (diagonalRamsey n : ℝ) +
        (Real.log (diagonalRamsey (2 ^ k) : ℝ) / (2 : ℝ) ^ k - δ) * j ≤
      Real.log (diagonalRamsey (n + j) : ℝ)

lemma bounded_steps (g : ℕ → ℝ) (a : ℝ) (B N : ℕ)
    (mono : ∀ n t : ℕ, N ≤ n → n ≤ t → g n ≤ g t)
    (step : ∀ n ≥ N, ∃ j : ℕ, 0 < j ∧ j ≤ B ∧ g n + a * j ≤ g (n + j))
    (m n : ℕ) (hn : N ≤ n) :
    g n + a * m ≤ g (n + m) + |a| * B := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    obtain ⟨j, hj, hjB, grow⟩ := step n hn
    by_cases fits : j ≤ m
    · have rest := ih (m - j) (by omega) (n + j) (by omega)
      rw [show n + j + (m - j) = n + m by omega, Nat.cast_sub fits] at rest
      linarith
    · have small : (m : ℝ) ≤ B := by exact_mod_cast (show m ≤ B by omega)
      exact add_le_add (mono n (n + m) hn (by omega))
        (mul_le_mul (le_abs_self a) small (Nat.cast_nonneg _) (abs_nonneg a))

/-- The defining sets decrease. Even without invoking finite Ramsey, if one
set is empty then all subsequent infima vanish and the log is constant. -/
lemma log_mono_tail : ∃ T : ℕ, ∀ n t : ℕ, T ≤ n → n ≤ t →
    Real.log (diagonalRamsey n : ℝ) ≤ Real.log (diagonalRamsey t : ℝ) := by
  let S (k : ℕ) := {N : ℕ | ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}
  have anti : Antitone S := by
    intro n t h N hN C
    have sub : (⊤ : SimpleGraph (Fin n)).IsContained (⊤ : SimpleGraph (Fin t)) :=
      (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb h)).isContained
    exact (hN C).imp sub.trans sub.trans
  by_cases h : ∀ k, (S k).Nonempty
  · refine ⟨0, fun n t _ hnt => ?_⟩
    have le : diagonalRamsey n ≤ diagonalRamsey t :=
      Nat.sInf_le (anti hnt (Nat.sInf_mem (h t)))
    by_cases hz : diagonalRamsey n = 0
    · simpa [hz] using Real.log_natCast_nonneg (diagonalRamsey t)
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) (by exact_mod_cast le)
  · obtain ⟨T, hT⟩ := not_forall.mp h
    have zero (n : ℕ) (hn : T ≤ n) : diagonalRamsey n = 0 := by
      change sInf (S n) = 0
      have empty := Set.not_nonempty_iff_eq_empty.mp (fun hn' : (S n).Nonempty =>
        hT (hn'.mono (anti hn)))
      rw [empty, Nat.sInf_empty]
    exact ⟨T, fun n t hn hnt => by rw [zero n hn, zero t (hn.trans hnt)]⟩

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R3.H1 := by
  intro upper localGrowth ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hK⟩ := localGrowth δ hδ
  obtain ⟨k, hk, M, bound⟩ := upper δ hδ K
  obtain ⟨B, N, step⟩ := hK k hk
  obtain ⟨T, mono⟩ := log_mono_tail
  let a := Real.log (diagonalRamsey (2 ^ k) : ℝ) / (2 : ℝ) ^ k - δ
  obtain ⟨L, hL⟩ := exists_nat_gt (|a| * B / δ)
  refine ⟨max (max T N) (max M L), ?_⟩
  intro m n hm hmn
  have large : |a| * B / δ ≤ m :=
    hL.le.trans (by exact_mod_cast (show L ≤ m by omega))
  have cost := (div_le_iff₀ hδ).mp large
  have grow := bounded_steps (fun i => Real.log (diagonalRamsey i : ℝ)) a B (max T N)
    (fun i j hi hij => mono i j (by omega) hij) (fun i hi => step i (by omega)) m n (by omega)
  have ub := bound m (by omega)
  rw [Nat.add_comm m n]
  dsimp [a, δ] at grow ub cost
  linarith

end OMA.R_opg_diagonal_ramsey_numbers_R3_H1_R1
