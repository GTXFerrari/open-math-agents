import State

namespace PrimorialReader

open OMA.S_mo_360496
open OddInterval

def prefixPrimes := (List.range 635).filter (fun p => decide (Nat.Prime p))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem first : State 635 11893830 115 := by
  have init : State 0 1 0 := by simp [State, P]
  apply replayPrimes_sound 0 _ 1 0 _ _ prefixPrimes init
    (List.Pairwise.filter _ List.pairwise_lt_range) (by decide)
  · intro p
    simp [prefixPrimes]
  · decide +kernel

def small := divisors.filter (fun p => decide (p ≤ 400))

def smallPacked : ℕ := 0x18d030a05fc0bd817502de059c0b0815d02b605440a5813d027204dc09981250236046408a810f021a041c08080fb01e203bc07480e501c6037c06980c7018a030405f80b5016602b405380a3013a025c04a808b0112020c03f807100da01ac033806500c20164029804f0092011c021803d007600d4017802b0052009400f801d002e004c008800d0016001c0028003

set_option maxRecDepth 120000 in
set_option maxHeartbeats 25000000 in
theorem small_eq : small.length = 77 ∧ pack small = smallPacked := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem first_interval :
    readBlocks 274 635 (candidates 635 (256*274) 77 smallPacked)
      (finish 24051075 13092) 11893830 115 = 1 := by decide +kernel

theorem start : State 140923 24051075 13092 := by
  have hs : ∀ p ∈ small, Nat.Prime p ∧ 2 < p ∧ p ≤ 400 := by
    intro p hp
    obtain ⟨hd,hl⟩ := List.mem_filter.mp hp
    have h := divisors_sound p hd
    exact ⟨h.1, h.2.1, of_decide_eq_true hl⟩
  have hc : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 400 → p ∈ small := by
    intro p hp h2 hle
    exact List.mem_filter.mpr ⟨divisors_complete p hp h2 (by omega), decide_eq_true hle⟩
  obtain ⟨js,hord,hmem,he⟩ := readBlocks_spec 635 274
    (candidates 635 (256*274) small.length (pack small)) (finish 24051075 13092)
  apply replay_sound 635 274 11893830 115 24051075 13092 js
    (by decide) (by decide) first hord
  · intro j
    rw [hmem]
    by_cases hi : j < 256*274
    · rw [candidates_bit 635 _ 400 j (by decide) (by decide) (by decide)
        (by decide) hi small hs hc (by decide)]
    · simp [hi]
  · rw [← he, small_eq.1, small_eq.2]
    exact first_interval

end PrimorialReader
