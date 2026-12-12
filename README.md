# Erdős Problem 939, variants `seven` and `eight`

**Label: unconditional classical formalization — not new mathematics,
not a novel resolution, not conditional, not a reduction.**
Registry-formalization rows only.

A natural number is `r`-full (or `r`-powerful) if every prime factor
`p` of it satisfies `p^r ∣ n`. `Erdos939Sums r` is the set of finsets
`S` of `r - 2` distinct positive `r`-full numbers, coprime as a set
(gcd 1), whose sum is also `r`-full (definition and statements
verbatim from google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/939.lean`, main `9c07ad10`, verified
live 2026-12-12, Apache-2.0; `Nat.Full` and `Finset.Coprime` verbatim
from FormalConjecturesForMathlib, Apache-2.0). This package proves,
in Lean 4 / Mathlib `v4.33.1`:

| Theorem | Statement | Source |
|---|---|---|
| `Erdos939.erdos_939.variants.seven` | `(Erdos939Sums 7).Nonempty` | Cambie (existence) |
| `Erdos939.erdos_939.variants.eight` | `(Erdos939Sums 8).Nonempty` | Cambie (existence) |

Not claimed: the main problem, `r = 4` (no example known), `r = 5`
(already proved in formal-conjectures as `erdos_939.variants.examples`),
infinitude for `r ≥ 6`, finiteness, triples, or Euler. A Palomar
registry scan on 2026-12-12 (`q=erdos_939`) found 0 entries, and
formal-conjectures states both variants as `sorry` with no
`formal_proof` link — so no proof was ported; `Solution.lean` is
original to this package.

## Proof

Explicit instances of the binomial construction recorded in the
erdosproblems.com/939 comments (GPT-5.5 Pro, prompted by Liam Price):
`(X+Y)^r = (X-Y)^r + ∑_{j odd} 2·C(r,j)·X^(r-j)·Y^j`, with parameters
optimized so each coefficient prime is boosted to exponent `≥ r` by
the `X`/`Y` factors (instead of the generic `X = q^r`, `Y = B^r`):

- **`r = 7`:** `X = 5^4·7^3 = 214375`, `Y = 2^6·3^7 = 139968`.
  Summands `(X-Y)^7`, `14X^6Y`, `70X^4Y^3`, `42X^2Y^5`, `2Y^7`,
  written in factored form
  `74407^7`, `2^7·3^7·5^24·7^19`, `2^19·3^21·5^17·7^13`,
  `2^31·3^36·5^8·7^7`, `2^43·3^49`; sum `354343^7`.
- **`r = 8`:** `X = 7^8 = 5764801`, `Y = 2^4 = 16`. Summands
  `(X-Y)^8`, `16X^7Y`, the `j = 3` term `112X^5Y^3` split as
  `14X^5Y^3 + 98X^5Y^3` (both pieces `8`-full and distinct),
  `112X^3Y^5`, `16XY^7`, in factored form
  `5764785^8`, `2^8·7^56`, `2^13·7^41`, `2^13·7^42`, `2^24·7^25`,
  `2^32·7^8`; sum `5764817^8`.

`r`-fullness of each factored summand follows from three elementary
lemmas proved in the file (product of `r`-full numbers; prime powers
`p^k`, `k ≥ r`; `r`-th powers). Distinctness, set coprimality, and
the sum identities are exact integer computations (`norm_num`).
No `native_decide`, no extra axioms.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit
python3 scripts/check-statements.py
python3 -O scripts/check-statements.py
```

CI builds both modules, requires both theorems to depend only on
`propext`, `Classical.choice`, `Quot.sound`, and runs statement
checks with falsifier controls (mutated signature/definition/`sorry`/
perturbed summands must be rejected) plus exact Python verification
of both examples and an `r = 6` boundary instance. `Challenge.lean`
carries the comparator `sorry`s by design; the solution path has none.

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.
