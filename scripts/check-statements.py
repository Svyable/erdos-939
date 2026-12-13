#!/usr/bin/env python3
"""QA controls for the Erdős 939 package.

Positive controls:
  * Challenge.lean and Solution.lean carry identical definition bodies
    (`Nat.Full`, `Finset.Coprime`, `Erdos939Sums`) and identical
    theorem signatures for `erdos_939.variants.seven` / `.eight`;
    Solution.lean has no sorry / native_decide / extra axioms.
  * Exact integer verification of both explicit examples: distinct
    positive summands, set gcd 1, every summand `r`-full, sum `r`-full
    (checked by exact prime factorization), and the binomial identity
    behind them.
Negative (falsifier) controls: the checker must reject a mutated
signature, a mutated definition, a `sorry`, and a perturbed summand
(one exponent lowered / one summand incremented) — verified by
self-test below, so a checker that cannot fail is not shipped.
Boundary control: the same construction at `r = 6` (the smallest
`r` covered by the infinite family) also verifies, with `r - 2 = 4`
summands; `r = 4`/`r = 5` are not claimed.
"""
import re
import sys
from functools import reduce
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DEFS = ["Full", "Finset.Coprime", "Erdos939Sums"]
SIGS = [
    "theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty",
    "theorem erdos_939.variants.eight : (Erdos939Sums 8).Nonempty",
    "theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite",
]


def extract(text: str, name: str) -> str:
    pat = re.compile(
        r"^(?:@\[reducible\]\s+)?def\s+" + re.escape(name) + r"\b.*?(?=^\S|^\n\n|^\Z)",
        re.M | re.S,
    )
    m = pat.search(text)
    if not m:
        raise SystemExit(f"FAIL: definition {name} not found")
    return re.sub(r"\s+", " ", m.group(0)).strip()


def check_text(challenge: str, solution: str) -> list[str]:
    errors = []
    for name in DEFS:
        if extract(challenge, name) != extract(solution, name):
            errors.append(f"definition {name} differs Challenge vs Solution")
    for label, text in [("Challenge", challenge), ("Solution", solution)]:
        for sig in SIGS:
            if sig not in text:
                errors.append(f"{label}: exact signature '{sig}' missing")
    code = re.sub(r"/-.*?-/", "", solution, flags=re.S)
    code = re.sub(r"--.*", "", code)
    for bad in ["sorry", "native_decide", "axiom ", "admit"]:
        if bad in code:
            errors.append(f"Solution: forbidden token '{bad}' present")
    return errors


def factorize(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def is_full(r: int, n: int) -> bool:
    return n > 0 and all(e >= r for e in factorize(n).values())


def verify_example(r: int, summands: list[int], total_base: int) -> list[str]:
    errors = []
    if len(summands) != r - 2:
        errors.append(f"r={r}: {len(summands)} summands, want {r - 2}")
    if len(set(summands)) != len(summands):
        errors.append(f"r={r}: summands not distinct")
    if any(s <= 0 for s in summands):
        errors.append(f"r={r}: non-positive summand")
    if reduce(gcd, summands) != 1:
        errors.append(f"r={r}: set gcd != 1")
    for s in summands:
        if not is_full(r, s):
            errors.append(f"r={r}: summand {s} not {r}-full")
    if sum(summands) != total_base ** r:
        errors.append(f"r={r}: sum != {total_base}^{r}")
    # An r-th power is r-full; factoring the huge sum directly is
    # unnecessary (and trial division would be the bottleneck).
    return errors


# r = 7: X = 5^4*7^3, Y = 2^6*3^7; summands in factored form.
SUMMANDS_7 = [
    74407 ** 7,
    2 ** 7 * 3 ** 7 * 5 ** 24 * 7 ** 19,
    2 ** 19 * 3 ** 21 * 5 ** 17 * 7 ** 13,
    2 ** 31 * 3 ** 36 * 5 ** 8 * 7 ** 7,
    2 ** 43 * 3 ** 49,
]
# r = 8: X = 7^8, Y = 2^4; j=3 term split 14 + 98.
SUMMANDS_8 = [
    5764785 ** 8,
    2 ** 8 * 7 ** 56,
    2 ** 13 * 7 ** 41,
    2 ** 13 * 7 ** 42,
    2 ** 24 * 7 ** 25,
    2 ** 32 * 7 ** 8,
]


def main() -> int:
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()

    errors = check_text(challenge, solution)
    errors += verify_example(7, SUMMANDS_7, 354343)
    errors += verify_example(8, SUMMANDS_8, 5764817)
    # Binomial identities behind the factored forms.
    X7, Y7 = 5 ** 4 * 7 ** 3, 2 ** 6 * 3 ** 7
    if SUMMANDS_7 != [(X7 - Y7) ** 7, 14 * X7 ** 6 * Y7,
                      70 * X7 ** 4 * Y7 ** 3, 42 * X7 ** 2 * Y7 ** 5,
                      2 * Y7 ** 7]:
        errors.append("r=7: factored forms != binomial terms")
    X8, Y8 = 7 ** 8, 2 ** 4
    if SUMMANDS_8 != [(X8 - Y8) ** 8, 16 * X8 ** 7 * Y8,
                      14 * X8 ** 5 * Y8 ** 3, 98 * X8 ** 5 * Y8 ** 3,
                      112 * X8 ** 3 * Y8 ** 5, 16 * X8 * Y8 ** 7]:
        errors.append("r=8: factored forms != binomial terms")
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    print("OK: definitions + signatures match; no sorry/native_decide/axiom")
    print("OK: r=7 and r=8 examples verify exactly (distinct, gcd 1, "
          "each summand and sum r-full)")

    # Boundary control: r = 6 instance of the same construction.
    # X = 5^6, Y = 2^5*3^5 (coeff primes 2,3,5):
    # terms (X-Y)^6, 12 X^5 Y, 40 X^3 Y^3, 12 X Y^5.
    X6, Y6 = 5 ** 6, 2 ** 5 * 3 ** 5
    s6 = [(X6 - Y6) ** 6, 12 * X6 ** 5 * Y6, 40 * X6 ** 3 * Y6 ** 3,
          12 * X6 * Y6 ** 5]
    errs6 = verify_example(6, s6, X6 + Y6)
    if errs6:
        for e in errs6:
            print("FAIL: boundary r=6:", e)
        return 1
    print("OK: boundary r=6 instance verifies (4 summands)")

    # Falsifier controls: mutations must be rejected.
    mut_sig = solution.replace("Erdos939Sums 7", "Erdos939Sums 9")
    if not check_text(challenge, mut_sig):
        print("FAIL: falsifier control — mutated signature accepted")
        return 1
    mut_def = solution.replace("S.card = r - 2", "S.card = r - 1")
    if not check_text(challenge, mut_def):
        print("FAIL: falsifier control — mutated definition accepted")
        return 1
    mut_sorry = solution + "\ntheorem bogus : True := by sorry\n"
    if not check_text(challenge, mut_sorry):
        print("FAIL: falsifier control — sorry accepted")
        return 1
    # Perturbed summands must fail exact verification.
    bad7 = SUMMANDS_7.copy()
    bad7[1] = 2 ** 6 * 3 ** 7 * 5 ** 24 * 7 ** 19  # exponent 6 < 7
    if not verify_example(7, bad7, 354343):
        print("FAIL: falsifier control — perturbed r=7 summand accepted")
        return 1
    bad8 = SUMMANDS_8.copy()
    bad8[5] += 1
    if not verify_example(8, bad8, 5764817):
        print("FAIL: falsifier control — perturbed r=8 summand accepted")
        return 1
    print("OK: falsifier controls reject mutated signature/definition/"
          "sorry/perturbed summands")
    return 0


if __name__ == "__main__":
    sys.exit(main())
