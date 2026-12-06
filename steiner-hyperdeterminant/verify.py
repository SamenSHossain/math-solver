#!/usr/bin/env python3
"""Reproduce every computational claim of this folder from nothing.

    python3 verify.py            # about two minutes, standard library only
    python3 verify.py --full     # adds the slow checks (needs numpy for the modular ones)

Exit status 0 means that every check passed.  Nothing is downloaded and no data
file is read: the trees, the Steiner distances, the hypermatrices, the
resultants and the nullvectors are all built here.

What each section establishes is stated in its heading; NOTE.md says which
statements are proved on paper and which are only confirmed by these runs.
"""
import argparse
import os
import random
import sys
import time
from functools import reduce
from itertools import combinations
from math import isqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from steinerlib import formula, nullvector, poly, resultant, trees  # noqa: E402
from steinerlib.cyclo import CyclotomicRing  # noqa: E402
from steinerlib.linalg import det_bareiss  # noqa: E402

LINES = []


def say(text=""):
    print(text, flush=True)
    LINES.append(text)


def section(title):
    say()
    say("=" * 100)
    say(title)
    say("=" * 100)


def from_factors(sign, factors):
    value = sign
    for p, e in factors.items():
        value *= p ** e
    return value


# Hyperdeterminant values printed in the literature (pairs are (k, n)).
# [CT24] J. Cooper, G. Tauscheck, arXiv:2402.15621v1, table in Section 1.
PUBLISHED_CT24 = {
    (4, 2): (-1, {2: 2, 7: 1}),
    (4, 3): (+1, {2: 12, 7: 1, 23: 4}),
    (4, 4): (-1, {2: 38, 3: 27, 5: 6, 7: 1, 13: 12}),
    (4, 5): (+1, {2: 203, 5: 32, 7: 1, 11: 32, 23: 24, 37: 8}),
    (6, 2): (-1, {11: 2, 31: 1}),
    (6, 3): (+1, {2: 14, 3: 16, 11: 4, 31: 1, 19231: 4}),
    (6, 4): (-1, {2: 82, 3: 17, 11: 8, 31: 1, 41: 12, 71: 6, 89: 6, 151: 24, 257: 24, 1511: 12}),
    (8, 2): (-1, {2: 6, 29: 2, 127: 1}),
    (8, 3): (+1, {2: 56, 13: 16, 29: 4, 113: 8, 127: 1, 1009: 8, 2143: 4}),
}
# [Z25] Y.-N. Zheng, Electron. J. Combin. 32(2) (2025) #P2.30, Remark 10 (Maple, path P_3, k = 10).
PUBLISHED_Z25 = {
    (10, 3): (+1, {2: 30, 5: 4, 7: 1, 19: 16, 37: 4, 73: 1, 271: 8, 307: 4, 449: 8, 739: 8,
                   26119: 8, 7222694395393: 4}),
}


def hyperdeterminant_from_definition(edges, n, k, **kwargs):
    """Resultant of S x^{k-1}, with S built entry by entry from pruned Steiner trees."""
    form = poly.steiner_form_definition(edges, n, k)
    system = poly.gradient_system(form, n, k)
    return resultant.resultant(system, n, k - 1, **kwargs)


# ---------------------------------------------------------------------------
def check_edge_formula(full):
    section("1. Lemma 1: the Steiner k-form from the definition equals  sum_e (s^k - a_e^k - b_e^k)")
    plan = {2: 8, 3: 8, 4: 7, 5: 6, 6: 5}
    if full:
        plan[7] = 4
    total = 0
    for n, kmax in plan.items():
        count = 0
        ntrees = 0
        for edges in trees.all_labeled_trees(n):
            ntrees += 1
            for k in range(2, kmax + 1):
                assert poly.steiner_form_definition(edges, n, k) == poly.steiner_form_edges(edges, n, k), (edges, k)
                count += 1
        total += count
        say(f"  n = {n}: all {ntrees} labeled trees, k = 2..{kmax}: identical polynomials ({count} comparisons)")
    say(f"  PASS ({total} polynomial identities)")


def check_normal_form():
    section("2. Lemma 2: f_T = G_{n,k} o Z_T with Z_T an integer matrix of determinant +-1 (every tree, every root)")
    total = 0
    for n, ks in ((2, (2, 3, 4, 5, 6)), (3, (2, 3, 4, 5, 6)), (4, (2, 3, 4, 5)), (5, (2, 3, 4)), (6, (2, 3))):
        for edges in trees.all_labeled_trees(n):
            for root in range(n):
                _, sub = trees.rooted_subtrees(edges, n, root)
                others = [v for v in range(n) if v != root]
                zmat = [[1] * n] + [[1 if u in sub[v] else 0 for u in range(n)] for v in others]
                assert abs(det_bareiss(zmat)) == 1
                for k in ks:
                    target = poly.compose_linear(poly.canonical_form_poly(n, k), zmat)
                    assert target == poly.steiner_form_definition(edges, n, k), (edges, root, k)
                    total += 1
    say(f"  PASS ({total} tree/root/k combinations, n <= 6)")


def check_direct_resultants(full):
    section("3. Hyperdeterminants computed directly (Macaulay resultant of S x^{k-1}) against the closed formula")
    for n in range(2, 7):
        values = {hyperdeterminant_from_definition(e, n, 2) for e in trees.all_unlabeled_trees(n)}
        assert values == {(1 - n) * (-2) ** (n - 2)} == {formula.value_group_determinant(n, 2)}
    say("  k = 2, n = 2..6, every tree: equals Graham-Pollak (1-n)(-2)^(n-2) and the formula")
    for k, n in ((4, 2), (6, 2), (8, 2), (10, 2), (12, 2), (4, 3), (6, 3), (8, 3), (4, 4)):
        want = formula.value_cyclotomic(n, k)
        tree_list = trees.all_unlabeled_trees(n)
        for edges in tree_list:
            t0 = time.time()
            assert hyperdeterminant_from_definition(edges, n, k) == want, (k, n, edges)
            assert hyperdeterminant_from_definition(edges, n, k, shake_first=True, seed=k * n) == want
            elapsed = time.time() - t0
        say(f"  (k, n) = ({k}, {n}): {len(tree_list)} tree(s), as given and after a random unimodular shake: "
            f"equal to the formula ({len(str(abs(want)))} digits, {elapsed:.1f}s per tree)")
    # relabelings of the same tree (tests the claim that simultaneous permutations do not change the sign)
    for edges in ([(0, 1), (1, 2)], [(0, 2), (1, 2)], [(0, 1), (0, 2)]):
        assert hyperdeterminant_from_definition(edges, 3, 4) == formula.value_cyclotomic(3, 4)
    say("  three labelings of the path on 3 vertices, k = 4: same value")
    # odd k, n = 2: the known formula is reproduced (for odd k and n >= 3 see section 6)
    for k in (3, 5, 7, 9):
        ring = CyclotomicRing(k - 1)
        prod = ring.one
        for j in range(k - 1):
            prod = ring.mul(prod, ring.sub(ring.v(j), ring.one))
        want = (-1) ** (k - 1) * ring.rational_value(prod)
        assert hyperdeterminant_from_definition([(0, 1)], 2, k) == want
        assert (want == 0) == (k % 6 == 1)
    say("  n = 2, k = 3, 5, 7, 9: equals (-1)^(k-1) prod_j ((1+zeta^j)^(k-1) - 1) [Cooper-Du 2024]; zero exactly for k = 7")
    if full:
        try:
            import numpy  # noqa: F401
        except ImportError:
            say("  (numpy not installed: modular spot checks of the large cases skipped)")
        else:
            primes = (2147483629, 2147483587)
            for k, n in ((6, 4), (4, 5)):
                want = formula.value_cyclotomic(n, k)
                for edges in trees.all_unlabeled_trees(n):
                    system = poly.gradient_system(poly.steiner_form_definition(edges, n, k), n, k)
                    for p in primes:
                        t0 = time.time()
                        got = resultant.resultant_mod(system, n, k - 1, p)
                        assert got == want % p, (k, n, edges, p)
                    say(f"  (k, n) = ({k}, {n}) tree {edges}: Macaulay quotient equals the formula modulo "
                        f"{primes[0]} and {primes[1]} ({time.time() - t0:.0f}s per prime)")
    say("  PASS")


def check_published_values():
    section("4. The closed formula against the ten hyperdeterminant values printed in the literature")
    for source, table in (("Cooper-Tauscheck arXiv:2402.15621", PUBLISHED_CT24),
                          ("Zheng, EJC 32(2) #P2.30, Remark 10", PUBLISHED_Z25)):
        for (k, n), (sign, factors) in table.items():
            want = from_factors(sign, factors)
            assert formula.value_cyclotomic(n, k) == want, (k, n)
            assert formula.value_group_determinant(n, k) == want, (k, n)
            fsign, flog = formula.value_float(n, k)
            assert fsign == sign and abs(flog - (len(str(abs(want))) - 1)) < 1.0
            say(f"  (k, n) = ({k:2d}, {n}): formula == printed value ({len(str(abs(want)))} digits)   [{source}]")
    say("  PASS (two exact evaluations of the formula, plus a floating-point evaluation of sign and size)")


def check_sign_and_square():
    section("5. Theorem B: det = (-1)^(n-1) (n-1) 2^((k-1)(n-2)) (2^(k-1)-1) N^2")
    cases = [(4, n) for n in range(2, 9)] + [(6, n) for n in range(2, 6)] + [(8, n) for n in range(2, 6)]
    cases += [(10, n) for n in range(2, 5)] + [(12, n) for n in range(2, 5)]
    cases += [(k, n) for k in range(14, 31, 2) for n in (2, 3)]
    for k, n in cases:
        value = formula.value_cyclotomic(n, k)
        d, m = k - 1, n - 1
        base = m * 2 ** (d * (m - 1)) * (2 ** d - 1)
        if value == 0:
            continue
        assert (value > 0) == (m % 2 == 0), (k, n)
        quotient, remainder = divmod(abs(value), base)
        assert remainder == 0 and isqrt(quotient) ** 2 == quotient, (k, n)
    say(f"  {len(cases)} pairs (k, n) with k <= 30: sign (-1)^(n-1) and the quotient is a perfect square")
    # Odd k, n = 2: det = prod_j (v_j - 1) = -(2^d - 1) * (integer)^2 <= 0, zero exactly when k = 1 mod 6.
    odd = list(range(3, 32, 2))
    for k in odd:
        d = k - 1
        ring = CyclotomicRing(d)
        prod = ring.one
        for j in range(d):
            prod = ring.mul(prod, ring.sub(ring.v(j), ring.one))
        value = ring.rational_value(prod)
        assert value <= 0 and (value == 0) == (k % 6 == 1), k
        quotient, remainder = divmod(-value, 2 ** d - 1)
        assert remainder == 0 and isqrt(quotient) ** 2 == quotient, k
    say(f"  odd k = 3..31, n = 2: the value is -(2^(k-1) - 1) times a square, so <= 0; zero exactly when k = 1 mod 6")
    say("  PASS")


def side_sums_from_multiplicities(ring, mu):
    """Values 2/(1+zeta^j) (j = 0 gives 1), repeated mu_j times: the prescribed side sums, for total 2."""
    values = []
    for j, count in enumerate(mu):
        if count:
            value = ring.one if j == 0 else ring.scale(ring.inv_one_plus_zeta(j), 2)
            values += [value] * count
    return values


def check_gradient_evaluators():
    section("6. The two fast evaluators of S x^{k-1} agree with term-by-term summation over the hypermatrix")
    ring = CyclotomicRing(5)
    rng = random.Random(1)
    count = 0
    for n, k in ((2, 6), (3, 6), (4, 6), (5, 4), (6, 4), (4, 5), (7, 3)):
        x = [tuple(rng.randint(-3, 3) for _ in range(ring.degree)) for _ in range(n)]
        assert nullvector.path_gradient(ring, x, k) == nullvector.path_gradient_bruteforce(ring, x, k)
        for edges in trees.all_unlabeled_trees(n):
            assert nullvector.tree_gradient(ring, edges, n, x, k) == \
                nullvector.tree_gradient_bruteforce(ring, edges, n, x, k)
            count += 1
        for size in range(1, n + 1):
            for subset in combinations(range(n), size):
                assert trees.steiner_distance(trees.path(n), n, subset) == max(subset) - min(subset)
    say(f"  path evaluator (entries max - min) and edge-formula evaluator: equal to brute force on {count} trees")
    # Odd k, n >= 3: an explicit nullvector, checked term by term from the hypermatrix, so the
    # hyperdeterminant is 0 (Cooper-Tauscheck 2023).  Side sums: total 0, two edges with 1 and
    # zeta_{2d} (whose d-th power is -1), every other edge 0.
    for k, n in ((3, 3), (5, 3), (3, 4), (5, 4), (3, 5)):
        d = k - 1
        ring_odd = CyclotomicRing(2 * d)
        for edges in trees.all_unlabeled_trees(n):
            side = [ring_odd.one, ring_odd.zeta(1)] + [ring_odd.zero] * (n - 3)
            x = nullvector.vector_for_tree(ring_odd, edges, n, 0, side, ring_odd.zero)
            assert any(not ring_odd.is_zero(c) for c in x)
            assert all(ring_odd.is_zero(c)
                       for c in nullvector.tree_gradient_bruteforce(ring_odd, edges, n, x, k))
    say("  odd k, n >= 3 (known case): explicit nullvectors for (k, n) = (3,3), (5,3), (3,4), (5,4), (3,5), all trees")
    say("  PASS")


def check_vanishing_k6():
    section("7. k = 6: the hyperdeterminant of a tree vanishes exactly when n = 1 mod 350  (counterexample n = 351)")
    reps, basis = formula.relation_basis(6)
    assert reps == [0, 1, 2] and basis in ([(288, 31, 31)], [(-288, -31, -31)])
    say("  all rational relations  a(1-1/v_0) + b(1-1/v_1) + c(1-1/v_2) = 0  are multiples of (a, b, c) = (288, 31, 31)")
    say("  => a factor of the product formula is zero iff n - 1 is a positive multiple of 288 + 31 + 31 = 350")
    assert formula.zero_factor_check(6, [288, 31, 31, 0, 0])
    assert not formula.zero_factor_check(6, [288, 31, 30, 0, 0])
    ring = CyclotomicRing(5)
    n, k = 351, 6
    two = ring.from_int(2)
    side = nullvector.k6_side_sums(ring)
    x = nullvector.vector_for_path(ring, side, two)
    assert any(not ring.is_zero(c) for c in x)
    assert ring.rational_value(reduce(ring.add, x)) == 2
    gradient = nullvector.path_gradient(ring, x, k)
    assert len(gradient) == n and all(ring.is_zero(c) for c in gradient)
    say("  path on 351 vertices: an explicit nonzero x in Z[zeta_5]^351 with (S x^5)_v = 0 for all 351 v,")
    say("    evaluated from the hypermatrix entries max - min in exact arithmetic")
    shuffled = nullvector.k6_side_sums(ring, seed=7)
    x2 = nullvector.vector_for_path(ring, shuffled, two)
    assert all(ring.is_zero(c) for c in nullvector.path_gradient(ring, x2, k))
    star = trees.star(n)
    xs = nullvector.vector_for_tree(ring, star, n, 0, side, two)
    assert any(not ring.is_zero(c) for c in xs)
    assert all(ring.is_zero(c) for c in nullvector.tree_gradient(ring, star, n, xs, k))
    rng = random.Random(5)
    for _ in range(3):
        edges = trees.prufer_to_tree([rng.randrange(n) for _ in range(n - 2)], n)
        root = rng.randrange(n)
        xr = nullvector.vector_for_tree(ring, edges, n, root, shuffled, two)
        assert any(not ring.is_zero(c) for c in xr)
        assert all(ring.is_zero(c) for c in nullvector.tree_gradient(ring, edges, n, xr, k))
    say("  star K_{1,350} and three random trees on 351 vertices: nonzero nullvectors (edge-formula evaluator)")
    control = nullvector.vector_for_path(ring, side[:-1], two)
    assert not all(ring.is_zero(c) for c in nullvector.path_gradient(ring, control, k))
    say("  control: the same recipe on 350 vertices is not a nullvector")
    say("  PASS")


def check_vanishing_other():
    section("8. Other even k: explicit zeros at (k, n) = (16, 684) and (10, 6805)")
    mu16 = [0] * 15
    mu16[3] = mu16[6] = 1
    mu16[5] = 681
    assert formula.zero_factor_check(16, mu16)
    ring = CyclotomicRing(15)
    x = nullvector.vector_for_path(ring, side_sums_from_multiplicities(ring, mu16), ring.from_int(2))
    assert any(not ring.is_zero(c) for c in x)
    assert all(ring.is_zero(c) for c in nullvector.path_gradient(ring, x, 16))
    say("  (16, 684): zero factor, and an explicit nullvector over Z[zeta_15] on the path, checked from max - min")
    mu10 = [0] * 9
    mu10[1] = mu10[2] = mu10[4] = 1
    mu10[3] = 6801
    assert formula.zero_factor_check(10, mu10)
    say("  (10, 6805): zero factor (three primitive 9th roots of unity and 6801 cube roots)")
    say("  PASS")


def check_classification(full):
    kmax = 80 if full else 40
    section(f"9. Theorem C: for even k <= {kmax}, some n has det = 0  iff  k-1 is neither 1 nor a prime = 3 mod 4")
    never, examples = [], []
    for k in range(2, kmax + 1, 2):
        traces = formula.orbit_traces(k)
        all_positive = all(t > 0 for t in traces.values())
        assert all_positive == formula.predicted_never_vanishes(k), (k, traces)
        if all_positive:
            never.append(k)
        else:
            n, mu = formula.orbit_constant_zero(k)
            assert formula.zero_factor_check(k, mu), k
            examples.append((k, n))
    say(f"  nonzero for every n >= 2 (all orbit traces positive): k in {never}")
    shown = ", ".join(f"k={k}: n={n}" if n < 10 ** 12 else f"k={k}: n~1e{len(str(n)) - 1}" for k, n in examples[:8])
    say(f"  every other even k <= {kmax}: an exact zero factor was constructed, e.g. {shown}")
    say("    (these n come from one Galois orbit plus the trivial character and are not claimed to be minimal)")
    say("  PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--full", action="store_true", help="also run the slow checks")
    parser.add_argument("--log", help="also write the report to this file")
    args = parser.parse_args()
    start = time.time()
    say(f"Steiner distance hyperdeterminants of trees: verification run (python {sys.version.split()[0]}"
        f"{', full' if args.full else ''})")
    check_edge_formula(args.full)
    check_normal_form()
    check_direct_resultants(args.full)
    check_published_values()
    check_sign_and_square()
    check_gradient_evaluators()
    check_vanishing_k6()
    check_vanishing_other()
    check_classification(args.full)
    say()
    say(f"ALL CHECKS PASSED in {time.time() - start:.0f}s")
    if args.log:
        with open(args.log, "w", encoding="utf-8") as handle:
            handle.write("\n".join(LINES) + "\n")


if __name__ == "__main__":
    main()
