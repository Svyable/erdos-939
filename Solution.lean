/-
  Erdős Problem 939, variants `seven` and `eight`:
  `(Erdos939Sums 7).Nonempty` and `(Erdos939Sums 8).Nonempty`.

  Label: unconditional classical formalization — not new mathematics,
  not a novel resolution, not conditional, not a reduction. Existence
  for `r = 7` and `r = 8` is due to Cambie, recorded on
  erdosproblems.com/939. No proof was ported: formal-conjectures
  `main` 9c07ad10 (verified live 2026-12-12) states both variants as
  `sorry` with no `formal_proof` link, and a Palomar registry scan on
  2026-12-12 (`q=erdos_939`) found 0 entries. The definitions below
  (`Nat.Full`, `Finset.Coprime`, `Erdos939Sums`) are copied verbatim
  from formal-conjectures / FormalConjecturesForMathlib (Apache
  License 2.0); everything else is original to this package.
  No `native_decide`, no extra axioms.

  Proof: explicit instances of the binomial construction recorded in
  the erdosproblems.com/939 comments (GPT-5.5 Pro, prompted by Liam
  Price): `(X+Y)^r = (X-Y)^r + ∑_{j odd} 2*C(r,j) X^(r-j) Y^j`.
  Parameters are optimized so every coefficient prime is boosted to
  exponent `≥ r` by the `X`/`Y` factors, instead of the generic
  `X = q^r`, `Y = B^r` choice:

  * `r = 7`: `X = 5^4 * 7^3 = 214375`, `Y = 2^6 * 3^7 = 139968`.
    Summands `(X-Y)^7`, `14 X^6 Y`, `70 X^4 Y^3`, `42 X^2 Y^5`,
    `2 Y^7`, written below in factored form; sum `(X+Y)^7 = 354343^7`.
  * `r = 8`: `X = 7^8 = 5764801`, `Y = 2^4 = 16`. Summands
    `(X-Y)^8`, `16 X^7 Y`, the `j = 3` term `112 X^5 Y^3` split as
    `14 X^5 Y^3 + 98 X^5 Y^3` (both pieces `8`-full, distinct), 
    `112 X^3 Y^5`, `16 X Y^7`, in factored form; sum
    `(X+Y)^8 = 5764817^8`.

  `r`-fullness of each factored summand follows from three elementary
  lemmas (product of `r`-full numbers, prime powers `p^k` with
  `k ≥ r`, and `r`-th powers). Distinctness, coprimality of the set,
  and the sum identity are exact integer computations (`norm_num`).
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD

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

/-! ### Elementary `r`-fullness lemmas -/

/-- A product of `r`-full numbers is `r`-full. -/
private theorem full_mul {r a b : ℕ} (ha : r.Full a) (hb : r.Full b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : r.Full (a * b) := by
  intro p hp
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  rcases (hprime.dvd_mul).mp hdvd with h | h
  · exact Dvd.dvd.mul_right
      (ha p (Nat.mem_primeFactors.mpr ⟨hprime, h, ha0⟩)) b
  · exact Dvd.dvd.mul_left
      (hb p (Nat.mem_primeFactors.mpr ⟨hprime, h, hb0⟩)) a

/-- A prime power `p^k` with `r ≤ k` is `r`-full. -/
private theorem full_prime_pow {r p k : ℕ} (hp : p.Prime) (h : r ≤ k) :
    r.Full (p ^ k) := by
  intro q hq
  obtain ⟨hqprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hqp : q ∣ p := hqprime.dvd_of_dvd_pow hdvd
  rcases (Nat.dvd_prime hp).mp hqp with h1 | rfl
  · exact absurd h1 hqprime.ne_one
  · exact pow_dvd_pow _ h

/-- An `r`-th power is `r`-full. -/
private theorem full_pow {r a : ℕ} (_ha : a ≠ 0) : r.Full (a ^ r) := by
  intro q hq
  obtain ⟨hqprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hqa : q ∣ a := hqprime.dvd_of_dvd_pow hdvd
  exact pow_dvd_pow_of_dvd hqa r

/-! ### The two explicit examples -/

/-- Cambie has also found solutions when $r=7$. -/
theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty := by
  use {74407 ^ 7, 2 ^ 7 * 3 ^ 7 * 5 ^ 24 * 7 ^ 19,
    2 ^ 19 * 3 ^ 21 * 5 ^ 17 * 7 ^ 13, 2 ^ 31 * 3 ^ 36 * 5 ^ 8 * 7 ^ 7,
    2 ^ 43 * 3 ^ 49}
  refine ⟨by norm_num [Finset.card_insert_of_notMem], ?_, ?_, ?_⟩
  · -- Coprime: the gcd of the five summands is 1.
    norm_num [Finset.Coprime, Finset.gcd_insert, Finset.gcd_singleton,
      gcd_eq_nat_gcd]
  · -- The sum is `354343 ^ 7`, hence `7`-full.
    have hsum : (∑ s ∈ ({74407 ^ 7, 2 ^ 7 * 3 ^ 7 * 5 ^ 24 * 7 ^ 19,
        2 ^ 19 * 3 ^ 21 * 5 ^ 17 * 7 ^ 13, 2 ^ 31 * 3 ^ 36 * 5 ^ 8 * 7 ^ 7,
        2 ^ 43 * 3 ^ 49} : Finset ℕ), s) = 354343 ^ 7 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    rw [hsum]
    exact full_pow (by norm_num)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by positivity, full_pow (by norm_num)⟩
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num)
      · apply full_mul _ _ (by norm_num) (by norm_num)
        · apply full_mul _ _ (by norm_num) (by norm_num)
          · exact full_prime_pow (by decide) (by norm_num)
          · exact full_prime_pow (by decide) (by norm_num)
        · exact full_prime_pow (by decide) (by norm_num)
      · exact full_prime_pow (by decide) (by norm_num)
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num)
      · apply full_mul _ _ (by norm_num) (by norm_num)
        · apply full_mul _ _ (by norm_num) (by norm_num)
          · exact full_prime_pow (by decide) (by norm_num)
          · exact full_prime_pow (by decide) (by norm_num)
        · exact full_prime_pow (by decide) (by norm_num)
      · exact full_prime_pow (by decide) (by norm_num)
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num)
      · apply full_mul _ _ (by norm_num) (by norm_num)
        · apply full_mul _ _ (by norm_num) (by norm_num)
          · exact full_prime_pow (by decide) (by norm_num)
          · exact full_prime_pow (by decide) (by norm_num)
        · exact full_prime_pow (by decide) (by norm_num)
      · exact full_prime_pow (by decide) (by norm_num)
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num)
      · exact full_prime_pow (by decide) (by norm_num)
      · exact full_prime_pow (by decide) (by norm_num)

/--
Cambie has also found solutions when $r=8$.

The source adds that the $r=8$ solution works "even with the sum of $5$ $8$-powerful numbers".
That is a stronger result than this statement, which asks for the $r - 2 = 6$ summands of
`Erdos939Sums`.
-/
theorem erdos_939.variants.eight : (Erdos939Sums 8).Nonempty := by
  use {5764785 ^ 8, 2 ^ 8 * 7 ^ 56, 2 ^ 13 * 7 ^ 41, 2 ^ 13 * 7 ^ 42,
    2 ^ 24 * 7 ^ 25, 2 ^ 32 * 7 ^ 8}
  refine ⟨by norm_num [Finset.card_insert_of_notMem], ?_, ?_, ?_⟩
  · norm_num [Finset.Coprime, Finset.gcd_insert, Finset.gcd_singleton,
      gcd_eq_nat_gcd]
  · have hsum : (∑ s ∈ ({5764785 ^ 8, 2 ^ 8 * 7 ^ 56, 2 ^ 13 * 7 ^ 41,
        2 ^ 13 * 7 ^ 42, 2 ^ 24 * 7 ^ 25, 2 ^ 32 * 7 ^ 8} : Finset ℕ), s)
        = 5764817 ^ 8 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    rw [hsum]
    exact full_pow (by norm_num)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by positivity, full_pow (by norm_num)⟩
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num) <;>
        exact full_prime_pow (by decide) (by norm_num)
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num) <;>
        exact full_prime_pow (by decide) (by norm_num)
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num) <;>
        exact full_prime_pow (by decide) (by norm_num)
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num) <;>
        exact full_prime_pow (by decide) (by norm_num)
    · refine ⟨by positivity, ?_⟩
      apply full_mul _ _ (by norm_num) (by norm_num) <;>
        exact full_prime_pow (by decide) (by norm_num)

end Erdos939

#print axioms Erdos939.erdos_939.variants.seven
#print axioms Erdos939.erdos_939.variants.eight
