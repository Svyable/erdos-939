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
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Lattice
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

/-! ### Refutation of universal finiteness by an unbounded six-full family

Exact target: FormalConjectures/ErdosProblems/939.lean,
erdos_939.variants.finite. The binomial construction is attributed
in the upstream statement to GPT-5.5 Pro prompted by Liam Price.
The prime-support proof uses the invariant method of DAO42
(yuj1r0/dao42 at 745cc46d48b08a2cacc2753bbeac0c94983cbe9e),
independently implemented; no donor code imported.
-/

/-- A coefficient supported on the last factor introduces no new primes. -/
private theorem full_absorb {r c x y : ℕ} (hx : r.Full x) (hy : r.Full y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hc : c ∣ y) :
    r.Full (c * x * y) := by
  intro p hp
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hdvd with h | h
  · rcases hprime.dvd_mul.mp h with h | h
    · exact Dvd.dvd.mul_left
        (hy p (Nat.mem_primeFactors.mpr ⟨hprime,h.trans hc,hy0⟩)) (c*x)
    · exact Dvd.dvd.mul_right
        (Dvd.dvd.mul_left (hx p (Nat.mem_primeFactors.mpr ⟨hprime,h,hx0⟩)) c) y
  · exact Dvd.dvd.mul_left
      (hy p (Nat.mem_primeFactors.mpr ⟨hprime,h,hy0⟩)) (c*x)

private theorem full_pow_multiple (r a j : ℕ) (ha : a ≠ 0) :
    r.Full ((a^r)^j) := by
  rw [← pow_mul, Nat.mul_comm r j, pow_mul]
  exact full_pow (pow_ne_zero _ ha)

private theorem self_le_six_pow (a : ℕ) (ha : 0 < a) : a ≤ a^6 := by
  have hpow : 0 < a^5 := by positivity
  calc
    a = a*1 := by simp
    _ ≤ a*a^5 := Nat.mul_le_mul_left a (by omega)
    _ = a^6 := by ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Symbolic construction, separating number-theoretic certificates from numerical specialization. -/
private theorem six_full_family (M q B X Y : ℕ)
    (hq : q.Prime) (hB : 0 < B) (hqB : B < q) (hM : M < q)
    (hXeq : X = q^6) (hYeq : Y = B^6) (hlarge : 1000*Y < X)
    (h12 : 12 ∣ Y) (h40 : 40 ∣ Y^3) (h12five : 12 ∣ Y^5) :
    ∃ S ∈ Erdos939Sums 6, M < ∑ s ∈ S, s := by
  classical
  let a : ℕ := (X-Y)^6
  let b : ℕ := 12*X^5*Y
  let c : ℕ := 40*X^3*Y^3
  let d : ℕ := 12*X*Y^5
  let S : Finset ℕ := {a,b,c,d}
  have hqX : q ≤ X := by rw [hXeq]; exact self_le_six_pow q hq.pos
  have hY : 0 < Y := by rw [hYeq]; exact pow_pos hB _
  have hYX : Y < X := by omega
  have hX : 0 < X := by omega
  have hZ : 0 < X-Y := by omega
  have ha0 : 0 < a := pow_pos hZ _
  have hb0 : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hX _)) hY
  have hc0 : 0 < c := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hX _)) (pow_pos hY _)
  have hd0 : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) hX) (pow_pos hY _)
  have hhalf : X ≤ 2*(X-Y) := by omega
  have hpow : X^5 ≤ (2*(X-Y))^5 := by gcongr
  have hcoeff : 12*Y*2^5 < X-Y := by omega
  have hba : b < a := by
    calc
      b = (12*Y)*X^5 := by dsimp [b]; ring
      _ ≤ (12*Y)*(2*(X-Y))^5 := Nat.mul_le_mul_left _ hpow
      _ = (12*Y*2^5)*(X-Y)^5 := by ring
      _ < (X-Y)*(X-Y)^5 := Nat.mul_lt_mul_of_pos_right hcoeff (pow_pos hZ _)
      _ = a := by dsimp [a]; ring
  have htwo : 2*Y < X := by omega
  have hsq : 4*Y^2 < X^2 := by
    calc
      4*Y^2 = (2*Y)^2 := by ring
      _ < X^2 := by gcongr
  have hYsq : 0 < Y^2 := by positivity
  have hcb : c < b := by
    have h : 40*Y^2 < 12*X^2 := by omega
    calc
      c = (40*Y^2)*(X^3*Y) := by dsimp [c]; ring
      _ < (12*X^2)*(X^3*Y) := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (pow_pos hX _) hY)
      _ = b := by dsimp [b]; ring
  have hdc : d < c := by
    have h : 12*Y^2 < 40*X^2 := by omega
    calc
      d = (12*Y^2)*(X*Y^3) := by dsimp [d]; ring
      _ < (40*X^2)*(X*Y^3) := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hX (pow_pos hY _))
      _ = c := by dsimp [c]; ring
  have hab : a ≠ b := ne_of_gt hba
  have hac : a ≠ c := ne_of_gt (hcb.trans hba)
  have had : a ≠ d := ne_of_gt (hdc.trans (hcb.trans hba))
  have hbc : b ≠ c := ne_of_gt hcb
  have hbd : b ≠ d := ne_of_gt (hdc.trans hcb)
  have hcd : c ≠ d := ne_of_gt hdc
  have hcard : S.card = 4 := by
    simp [S,hab,hac,had,hbc,hbd,hcd]
  have hcop : Nat.Coprime a b := by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpb
    have hpZ : p ∣ X-Y := hp.dvd_of_dvd_pow (show p ∣ (X-Y)^6 from hpa)
    have hpb' : p ∣ 12*X^5*Y := hpb
    have hXY : p ∣ X ∨ p ∣ Y := by
      rcases hp.dvd_mul.mp hpb' with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inr (h.trans h12)
        · exact Or.inl (hp.dvd_of_dvd_pow h)
      · exact Or.inr h
    have hboth : p ∣ X ∧ p ∣ Y := by
      rcases hXY with h | h
      · refine ⟨h, ?_⟩
        have hh := Nat.dvd_sub h hpZ
        rwa [show X-(X-Y)=Y by omega] at hh
      · refine ⟨?_, h⟩
        have hh := Nat.dvd_add hpZ h
        rwa [Nat.sub_add_cancel (le_of_lt hYX)] at hh
    have hpq : p ∣ q := hp.dvd_of_dvd_pow (hXeq ▸ hboth.1)
    have hpB : p ∣ B := hp.dvd_of_dvd_pow (hYeq ▸ hboth.2)
    rcases (Nat.dvd_prime hq).mp hpq with h | h
    · subst p; exact dvd_refl 1
    · have hp_le := Nat.le_of_dvd hB hpB
      omega
  have hgcd : S.Coprime := by
    have haS : a ∈ S := by simp [S]
    have hbS : b ∈ S := by simp [S]
    have hgA : S.gcd id ∣ a := Finset.gcd_dvd haS
    have hgB : S.gcd id ∣ b := Finset.gcd_dvd hbS
    have hg := Nat.dvd_gcd hgA hgB
    change Nat.gcd a b = 1 at hcop
    rw [hcop] at hg
    exact Nat.dvd_one.mp hg
  have hsum : (∑ s ∈ S, s) = (X+Y)^6 := by
    have hs : (∑ s ∈ S, s) = a+b+c+d := by
      simp [S,hab,hac,had,hbc,hbd,hcd,Finset.sum_insert,add_assoc]
    rw [hs]
    have key (z y : ℕ) : z^6 + 12*(z+y)^5*y + 40*(z+y)^3*y^3 +
        12*(z+y)*y^5 = ((z+y)+y)^6 := by ring
    simpa only [a,b,c,d,Nat.sub_add_cancel (le_of_lt hYX)] using key (X-Y) Y
  have hfa : (6).Full a := full_pow (ne_of_gt hZ)
  have hfb : (6).Full b := by
    apply full_absorb
    · rw [hXeq]; exact full_pow_multiple 6 q 5 hq.ne_zero
    · rw [hYeq]; exact full_pow (ne_of_gt hB)
    · exact pow_ne_zero _ (ne_of_gt hX)
    · exact ne_of_gt hY
    · exact h12
  have hfc : (6).Full c := by
    apply full_absorb
    · rw [hXeq]; exact full_pow_multiple 6 q 3 hq.ne_zero
    · rw [hYeq]; exact full_pow_multiple 6 B 3 (ne_of_gt hB)
    · exact pow_ne_zero _ (ne_of_gt hX)
    · exact pow_ne_zero _ (ne_of_gt hY)
    · exact h40
  have hfd : (6).Full d := by
    apply full_absorb
    · rw [hXeq]; exact full_pow hq.ne_zero
    · rw [hYeq]; exact full_pow_multiple 6 B 5 (ne_of_gt hB)
    · exact ne_of_gt hX
    · exact pow_ne_zero _ (ne_of_gt hY)
    · exact h12five
  refine ⟨S, ⟨by simpa using hcard,hgcd,?_,?_⟩,?_⟩
  · rw [hsum]
    exact full_pow (ne_of_gt (Nat.add_pos_left hX _))
  · intro s hs
    change s ∈ ({a,b,c,d} : Finset ℕ) at hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨ha0,hfa⟩
    · exact ⟨hb0,hfb⟩
    · exact ⟨hc0,hfc⟩
    · exact ⟨hd0,hfd⟩
  · rw [hsum]
    have hqsum : q ≤ X+Y := by omega
    exact hM.trans_le (hqsum.trans (self_le_six_pow _ (Nat.add_pos_left hX _)))

set_option maxRecDepth 4096 in
/-- Four distinct positive six-full summands with arbitrarily large total. -/
theorem six_full_unbounded (M : ℕ) :
    ∃ S ∈ Erdos939Sums 6, M < ∑ s ∈ S, s := by
  obtain ⟨q,hqbound,hq⟩ := Nat.exists_infinite_primes (M+1000*30^6+1)
  have hqX := self_le_six_pow q hq.pos
  have hqB : 30 < q := by omega
  have hM : M < q := by omega
  have hlarge : 1000*30^6 < q^6 := by omega
  exact six_full_family M q 30 (q^6) (30^6) hq (by decide) hqB hM
    rfl rfl hlarge (by norm_num) (by norm_num) (by norm_num)

/-- Infinitely many solutions already at r = 6. -/
theorem six_full_infinite : (Erdos939Sums 6).Infinite := by
  intro hfinite
  have hbdd := (hfinite.image (fun S : Finset ℕ => ∑ s ∈ S, s)).bddAbove
  obtain ⟨M,hM⟩ := bddAbove_def.mp hbdd
  obtain ⟨S,hS,hgt⟩ := six_full_unbounded M
  exact (not_lt_of_ge (hM _ ⟨S,hS,rfl⟩)) hgt

/-- Exact Formal Conjectures refutation of universal finiteness. -/
theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  intro h
  exact six_full_infinite (h 6 (by decide))

end Erdos939

#print axioms Erdos939.erdos_939.variants.seven
#print axioms Erdos939.erdos_939.variants.eight

#print axioms Erdos939.six_full_unbounded
#print axioms Erdos939.six_full_infinite
#print axioms Erdos939.erdos_939.variants.finite
