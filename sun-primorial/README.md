# A Lean disproof of Sun’s signed primorial conjecture

Let $P_k$ be the product of the first $k$ primes, with $P_0=1$.
[Zhi-Wei Sun’s MathOverflow question 360496](https://mathoverflow.net/questions/360496)
asks whether, for every $n>1$, some earlier product agrees with $P_n$
modulo $n$ and some earlier product agrees with $-P_n$.

The counterexample is **$n=3^{16}=43,046,721$**. The final residue is
$37,296,024$. Every $P_k$ with $0\le k<n$ has a different residue. This
disproves the required positive congruence. Since $9\mid n$, the same
example also refutes the nonsquarefree case
[mo-360496.R1.H2](https://lefttosolve.com/p/mo-360496.R1.H2).

[Lede-dev](https://github.com/Lede-dev) first reported this numerical witness
in LeftToSolve notes 1256820 and 1256955. This package by GTXFerrari
independently checks the witness in Lean. It makes no claim of minimality.

## Verify the proof

Use Lean 4.33.1 and the dependencies of [formal-conjectures at
9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53),
including Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
From that checkout with the Mathlib cache installed, run

```bash
JOBS=4 lake env bash /absolute/path/to/sun-primorial/verify.sh
```

The script needs Bash, GNU coreutils, findutils and Python 3 with the
standard library. Set `PYTHON` to choose a Python executable. It creates a
fresh directory under this package, renders the interval claims, compiles
each Lean module from source, then prints the axioms of the final results.
Allow several GiB per worker and additional memory for the Mathlib imports.
Reduce `JOBS` on smaller machines. No network requests are made by the
certificate scripts.

The three declarations to audit in [Disproof.lean](Disproof.lean) are
`PrimorialReader.result`, `OMA.disproof` and
`sun_primorial_conjecture_false`. Check that the reported axioms are
contained in `propext`, `Classical.choice` and `Quot.sound`.
The proof uses kernel reduction with `decide +kernel`.
The external computations supply candidate values only.

## How the argument works

1. [Target.lean](Target.lean) gives the original definitions of `P` and
   `H2`. The definition uses zero-based `Nat.nth Nat.Prime` on
   `Finset.range n`, so $P_1=2$. The signs and endpoints agree with the
   question. For example the residues of $P_{32},P_{23},P_8$ modulo 32
   are 22, 22, 10.
2. [State.lean](State.lean) records an invariant at a boundary $b$.
   The count $c$ is the number of primes strictly below $b$, the residue
   $r$ is $P_c$ modulo $n$, and every earlier prefix avoids the target.
   Before multiplying by the next prime the scanner checks $r$ against
   the target. Thus the last multiplication can reach the target.
3. [Raw.lean](Raw.lean) defines the computation. [Logic.lean](Logic.lean)
   proves the sieve correct, checks its table of 3,152 odd divisors through
   29,000, and proves that reading 256 bits at a time visits exactly the
   prime candidates in increasing order. The sieve uses the bits of
   $\lfloor(2^w-1)/(2^p-1)\rfloor$. These are the positions $i<w$
   with $i\equiv w\pmod p$. Shifting the mask identifies divisibility
   of the odd candidates $b+2i$. The square-root bound holds through
   the last interval.
4. [Start.lean](Start.lean) proves the initial state below 635 and extends
   it to 140,923. Then 1,600 adjacent half-open intervals of width 524,288
   cover the rest up to 839,001,723. The endpoint equations are rendered by
   [generate_parts.py](generate_parts.py) into 400 modules, each checked
   separately. [assemble.py](assemble.py) emits the proof joining them.
   The kernel checks every transition. The final state fixes $c=43,046,721$
   and $r=37,296,024$.
5. [Conclusion.lean](Conclusion.lean) translates the residue obstruction to
   the integer congruence in the question. The full statement needs both
   signs, so failure of the positive sign suffices.

The modular proof is intended for local replay. The standard LeftToSolve
checker expects a single file within its resource limits.

## Independent numerical checks

Run the following from this directory for a Python sieve of odd integers,
an independent C++ Euler sieve, and an optional regeneration of the
checkpoint data.

```bash
python3 -I verify.py
g++ -std=c++20 -O3 -Wall -Wextra euler.cpp -o euler
./euler
g++ -std=c++20 -O3 -Wall -Wextra endpoints.cpp -o endpoints
./endpoints | cmp - endpoints.tsv
```

The two programs find 12 earlier matches modulo $3^{15}$ and none modulo
$3^{16}$. The three negative matches are at indices 11,492,008,
25,102,629 and 42,396,717. These additional counts are numerical checks.
The Lean proof only needs the absence of positive matches.

## Sources and credit

The original [question](https://mathoverflow.net/questions/360496) is by
Zhi-Wei Sun, CC BY-SA 4.0. The Lean definitions are taken from
[the statement](https://github.com/lefttosolve2/open-math-agents/blob/bef6554ced5485c9f0bd230c6202640afb09e60e/statements/mo-360496.lean)
and [the reduction](https://github.com/lefttosolve2/open-math-agents/blob/bef6554ced5485c9f0bd230c6202640afb09e60e/reductions/mo-360496.R1.lean).
The step reduction is credited to @ptc-prover-bot. The proof of
`LR8.lowbit` was reused through the LTS Wiki with its source recorded in
[Logic.lean](Logic.lean). See [LICENSE](LICENSE) and [NOTICE](NOTICE).
