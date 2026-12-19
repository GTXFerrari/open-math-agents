import Target
import Logic

namespace PrimorialReader

open OMA.S_mo_360496
open OddInterval

/-- c counts the primes strictly below b. All earlier residues avoid the target. -/
def State (b r c : ℕ) : Prop :=
  Nat.count Nat.Prime b = c ∧ P c % 43046721 = r ∧
    ∀ k < c, P k % 43046721 ≠ 37296024

theorem State.gap {b r c t : ℕ} (initial : State b r c) (ht : b ≤ t)
    (none : ∀ p, b ≤ p → p < t → ¬ Nat.Prime p) : State t r c := by
  induction t, ht using Nat.le_induction with
  | base => exact initial
  | succ t ht ih =>
    have prev := ih (fun p hl hu => none p hl (by omega))
    exact ⟨(Nat.count_succ_eq_count (none t ht (by omega))).trans prev.1, prev.2⟩

theorem State.next {p r c : ℕ} (initial : State p r c) (hp : p.Prime)
    (hne : r ≠ 37296024) : State (p+1) (r*p%43046721) (c+1) := by
  obtain ⟨hc,hr,hs⟩ := initial
  have hpc : Nat.nth Nat.Prime c = p := by rw [← hc, Nat.nth_count hp]
  refine ⟨by rw [Nat.count_succ_eq_succ_count hp, hc], ?_, ?_⟩
  · rw [← hr, Nat.mod_mul_mod]
    unfold P
    rw [Finset.prod_range_succ, hpc]
  · intro k hk
    rcases Nat.lt_or_eq_of_le (show k ≤ c by omega) with h | h
    · exact hs _ h
    · rwa [h, hr]

def replayPrimes (cont : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], r, c => cont r c
  | p :: ps, r, c => if r = 37296024 then 0 else
      replayPrimes cont ps (r*p%43046721) (c+1)

theorem replayPrimes_map (b : ℕ) (cont : ℕ → ℕ → ℕ) (js : List ℕ) :
    replayPrimes cont (js.map (fun i => b+2*i)) = replay b cont js := by
  induction js with
  | nil => funext r c; rfl
  | cons i js ih => funext r c; simp only [List.map_cons, replayPrimes, replay, ih]

theorem replayPrimes_sound (b t r c s d : ℕ) (l : List ℕ)
    (start : State b r c) (ordered : l.Pairwise (· < ·)) (hbt : b ≤ t)
    (exactly : ∀ p, p ∈ l ↔ b ≤ p ∧ p < t ∧ Nat.Prime p)
    (ok : replayPrimes (finish s d) l r c = 1) : State t s d := by
  induction l generalizing b r c with
  | nil =>
    simp [replayPrimes, finish] at ok
    obtain ⟨rfl, rfl⟩ := ok
    apply start.gap hbt
    intro p hl hu hp
    simpa using (exactly p).mpr ⟨hl,hu,hp⟩
  | cons p ps ih =>
    obtain ⟨lo,hi,hp⟩ := (exactly p).mp List.mem_cons_self
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    have before : State p r c := by
      apply start.gap lo
      intro q hq hqp hpr
      rcases List.mem_cons.mp ((exactly q).mpr ⟨hq, hqp.trans hi, hpr⟩) with h|h
      · omega
      · exact (first q h).not_ge hqp.le
    have hne : r ≠ 37296024 := by
      intro h
      simp [replayPrimes, h] at ok
    rw [replayPrimes, if_neg hne] at ok
    apply ih _ _ _ (before.next hp hne) rest hi _ ok
    intro q
    constructor
    · intro h
      exact ⟨first q h, ((exactly q).mp (List.mem_cons_of_mem _ h)).2⟩
    · rintro ⟨hl,hu,hpr⟩
      exact (List.mem_cons.mp ((exactly q).mpr ⟨by omega,hu,hpr⟩)).resolve_left (by omega)

theorem replay_sound (b n r c s d : ℕ) (js : List ℕ) (hb : 2 < b) (ho : Odd b)
    (start : State b r c) (ordered : js.Pairwise (· < ·))
    (exactly : ∀ j, j ∈ js ↔ j < 256*n ∧ (b+2*j).Prime)
    (ok : replay b (finish s d) js r c = 1) : State (b+512*n) s d := by
  apply replayPrimes_sound b _ r c s d (js.map (fun j => b+2*j)) start
    (ordered.map _ (fun i j h => by omega)) (by omega) _ _
  · intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨h, hp⟩ := (exactly j).mp hj
      exact ⟨by omega, by omega, hp⟩
    · rintro ⟨hl,hu,hp⟩
      have := hp.eq_two_or_odd
      obtain ⟨k,hk⟩ := ho
      have he : b+2*((p-b)/2) = p := by omega
      exact ⟨(p-b)/2, (exactly _).mpr ⟨by omega, he.symm ▸ hp⟩, he⟩
  · rwa [replayPrimes_map]

theorem advance (b r c s d : ℕ) (hlo : 29000 < b) (ho : Odd b)
    (htop : b+524288 ≤ 29001^2)
    (ok : run b r c s d = 1) (start : State b r c) : State (b+524288) s d := by
  obtain ⟨js,hord,hmem,he⟩ := interval_spec b 1024 hlo ho htop (finish s d)
  apply replay_sound b 1024 r c s d js (by omega) ho start hord hmem
  rw [← he]
  exact ok

end PrimorialReader
