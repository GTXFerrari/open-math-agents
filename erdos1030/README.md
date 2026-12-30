# The factor of two in a proposed Ramsey construction

This certificate refutes [the second hypothesis of the split](https://github.com/lefttosolve2/open-math-agents/blob/0334b9b323c607bad27b4a8cbef8873ca44d4746/reductions/Erdos1030.erdos_1030.R3.H2.R1.lean#L24-L31), `Erdos1030.erdos_1030.R3.H2.R1.H2`. The [implication at the bottom of that file](https://github.com/lefttosolve2/open-math-agents/blob/0334b9b323c607bad27b4a8cbef8873ca44d4746/reductions/Erdos1030.erdos_1030.R3.H2.R1.lean#L33-L39) uses only H1. A false H2 would prevent completion under a rule that requires both. H1 and [the Erdős–Sós question](https://www.erdosproblems.com/1030) remain open.

## Why the second hypothesis fails

Write D(k) = R(k,k) and T(k) = R(k+1,k). For a fixed positive δ, let n = ⌊(1+δ)D(k)⌋. Both hypotheses require a graph on **2n** vertices with at most n forbidden sets in total. A forbidden set is a red (k+1)-clique or a blue k-clique. H1 allows 0 < δ ≤ 1, while H2 requires δ > 1.

1. Fix a positive integer b. Once k ≥ b², repeatedly delete a vertex in at least b still-unhit forbidden sets and mark those sets hit. This takes at most n/b vertices. Each remaining set has at least b² elements, and each vertex belongs to fewer than b remaining sets. Double counting gives at most 2n/b remaining sets. One more vertex per remaining set suffices.
2. Removing these vertices leaves at least 2n−3n/b vertices with no forbidden sets. Hence T(k) exceeds that lower bound. Since D(k) ≥ k, the rounding loss is negligible. For every fixed c < 2(1+δ), take b large enough and obtain cD(k) < T(k) for all sufficiently large k.
3. If δ > 1, take c = 3+δ > 4. The inequality T(k) ≤ D(k+1) would then force growth faster than 4ᵏ. The elementary bound D(k) ≤ binom(2k,k) ≤ 4ᵏ rules this out.

The proof uses only the binomial bound for this contradiction. It is independent of any proposed asymptotic estimate for the diagonal Ramsey numbers. In particular it uses no form of the Diagonal Conjecture.

## How strong is the first hypothesis?

[RamseyWindow.lean](RamseyWindow.lean) proves that H1 is equivalent to the existence of a fixed c > 2 such that T(k) > cD(k) for all sufficiently large k. In one direction take c = 2+δ. In the other, the same growth argument gives c ≤ 4. Set δ = (c−2)/2. Then 2n < T(k), so a graph with zero forbidden sets is available. The file also proves H1 equivalent to the original [parent construction](https://github.com/lefttosolve2/open-math-agents/blob/0334b9b323c607bad27b4a8cbef8873ca44d4746/reductions/Erdos1030.erdos_1030.R3.lean#L44-L54), which simply requires δ > 0.

[RamseyConsequences.lean](RamseyConsequences.lean) proves the elementary recursion T(k) ≤ D(k) + R(k+1,k−1). It follows that the construction forces R(k+1,k−1) > (1+ε)D(k) for some fixed ε > 0 at every sufficiently large k. Even infinitely many instances of the opposite weak inequality R(k+1,k−1) ≤ D(k), a special case of the [Diagonal Conjecture](https://arxiv.org/abs/1810.11386), would preclude this construction.

## Verification

The named theorem [OMA.disproof](Check.lean) has type `¬ OMA.R_Erdos1030_erdos_1030_R3_H2_R1.H2` from the supplied upstream import. The proof of the hitting bound is `RamseyWindow.cheap_hit`. The exact threshold, refutation and additional obstruction are `lower_branch_iff`, `upper_branch_impossible` and `diagonal_obstruction` in the same namespace. The induced graph and mapped-clique proofs build on work by @Saschadss, credited in the code. The imported Ramsey construction uses @Saschadss's reduction and the split by @adavidzh.

Use Lean 4.33.1 and a prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run the following from its root with the path to the extracted certificate. The replay checks the local source digests, builds into a separate directory, verifies the named axioms, and optionally replays the complete dependency closure.

```sh
lake build 'FormalConjectures.ErdosProblems.«1030»'
lake env python3 -I /path/to/certificate/verify.py
lake env python3 -I /path/to/certificate/verify.py --fresh
```

The two files under OMAReductions reproduce [the pinned upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/0334b9b323c607bad27b4a8cbef8873ca44d4746/reductions). The audit requires the absence of any axioms beyond propext, Classical.choice and Quot.sound in the listed results. The independent verification does not submit anything to the desk.
