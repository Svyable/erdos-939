/-
  Erdős Problem 939 — Challenge (Palomar-style package).

  Definitions and theorem statements copied from
  `FormalConjectures/ErdosProblems/939.lean` and
  `FormalConjecturesForMathlib/Data/Nat/Full.lean`
  (google-deepmind/formal-conjectures, `main` 9c07ad10, verified live
  2026-12-12; Apache License 2.0), where
  `erdos_939.variants.seven` and `erdos_939.variants.eight` are still
  `sorry` with no `formal_proof` link. A Palomar registry scan on
  2026-12-12 found no entry for problem 939 (`q=erdos_939`: 0 entries).

  Classical formalization, not new mathematics: existence for `r = 7`
  and `r = 8` is due to Cambie (recorded on erdosproblems.com/939);
  the proof in `Solution.lean` uses explicit instances of the
  binomial construction recorded in the site comments (GPT-5.5 Pro,
  prompted by Liam Price), with parameters optimized for this package.
  `Solution.lean` does not import this file (Palomar convention: the
  comparator checks the two agree).

  Not claimed: the main problem, `r = 4` (no example known), `r = 5`
  (already proved in formal-conjectures as `erdos_939.variants.examples`),
  infinitude for `r ≥ 6`, or any other variant.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Lattice

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
(Verbatim from FormalConjecturesForMathlib, Apache-2.0.)
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

end Nat

/-- A Finset of numbers is coprime, or relatively prime, if its `gcd` is 1.
(Verbatim from FormalConjecturesForMathlib, Apache-2.0.) -/
@[reducible] def Finset.Coprime (S : Finset ℕ) : Prop := S.gcd id = 1

open Nat

namespace Erdos939

/--
A set `S` belongs to `Erdos939Sums r` if it meets the following criteria:
- The elements are positive. `0` has no prime factors, so it is vacuously `r`-powerful, and
  the source means positive integers.
- The size of the set is `$|S| = r - 2$`.
- The elements of the set are coprime (their greatest common divisor is 1).
- Every element in `S` is an `$r$-powerful` number.
- The sum of the elements in `S`, i.e., `$\sum_{s \in S} s$`, is also an `$r$-powerful` number.

The summands are taken to be distinct (`S` is a `Finset`). The source does not say whether
repeated summands are allowed; all known examples and constructions use distinct summands.
(Verbatim from formal-conjectures, Apache-2.0.)
-/
def Erdos939Sums (r : ℕ) :=
    {S : Finset ℕ | S.card = r - 2 ∧ S.Coprime ∧ r.Full (∑ s ∈ S, s) ∧
      ∀ s ∈ S, 0 < s ∧ r.Full s}

/-- Cambie has also found solutions when $r=7$. -/
theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty := by
  sorry

/--
Cambie has also found solutions when $r=8$.

The source adds that the $r=8$ solution works "even with the sum of $5$ $8$-powerful numbers".
That is a stronger result than this statement, which asks for the $r - 2 = 6$ summands of
`Erdos939Sums`.
-/
theorem erdos_939.variants.eight : (Erdos939Sums 8).Nonempty := by
  sorry

/-- Exact refutation of universal finiteness (Formal Conjectures 939). -/
theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  sorry

end Erdos939
