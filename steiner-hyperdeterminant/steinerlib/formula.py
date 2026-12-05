"""The closed formula (Theorem A) and the vanishing criterion (Theorem C).

For even k, d = k-1, m = n-1, zeta = exp(2 pi i / d), v_j = (1 + zeta^j)^d:

    det S_k(T) = (-1)^m * prod over (j_1..j_m) in Z_d^m of
                 [ m * v_{j_1}...v_{j_m}  -  sum_i prod_{l != i} v_{j_l} ].

Three independent evaluations are provided:
  * value_group_determinant: the product over all characters of Z_d^m is the
    determinant of the multiplication matrix of one element of the integral
    group ring Z[Z_d^m]  (integers only);
  * value_cyclotomic: the product is grouped by multiplicity vectors and
    multiplied out in Z[zeta_d]  (integers only);
  * value_float: the product in floating point, with v_j = (-1)^j (2 cos(pi j/d))^d.
"""
from itertools import combinations_with_replacement, product
from math import comb, cos, factorial, pi

from .cyclo import CyclotomicRing, orbit_classes
from .linalg import det_bareiss


def _check(n, k):
    if k < 2 or k % 2:
        raise ValueError("the closed formula is for even k >= 2")
    if n < 2:
        raise ValueError("n >= 2 is required")


def value_group_determinant(n, k):
    _check(n, k)
    d, m = k - 1, n - 1
    # (1 + x)^d mod (x^d - 1): coefficient of x^a
    c = [2] + [comb(d, a) for a in range(1, d)]
    group = list(product(range(d), repeat=m))
    element = {}
    for a in group:
        full = m
        for ai in a:
            full *= c[ai]
        minus = 0
        for i in range(m):
            if a[i] == 0:
                term = 1
                for l in range(m):
                    if l != i:
                        term *= c[a[l]]
                minus += term
        element[a] = full - minus
    index = {a: i for i, a in enumerate(group)}
    matrix = [[0] * len(group) for _ in group]
    for a in group:
        row = matrix[index[a]]
        for b in group:
            row[index[b]] = element[tuple((x - y) % d for x, y in zip(a, b))]
    return (-1) ** m * det_bareiss(matrix)


def multiplicity_vectors(d, m):
    """All (mu_0, ..., mu_{d-1}) of non-negative integers with sum m."""
    for combo in combinations_with_replacement(range(d), m):
        mu = [0] * d
        for j in combo:
            mu[j] += 1
        yield tuple(mu)


def factor_cyclotomic(ring, vs, mu, m):
    """m * prod_j v_j^mu_j - sum_j mu_j * v_j^(mu_j - 1) * prod_{l != j} v_l^mu_l   in Z[zeta_d]."""
    d = ring.d
    powers = [ring.power(vs[j], mu[j]) for j in range(d)]
    full = ring.one
    for j in range(d):
        if mu[j]:
            full = ring.mul(full, powers[j])
    total = ring.scale(full, m)
    for j in range(d):
        if mu[j]:
            term = ring.power(vs[j], mu[j] - 1)
            for l in range(d):
                if l != j and mu[l]:
                    term = ring.mul(term, powers[l])
            total = ring.sub(total, ring.scale(term, mu[j]))
    return total


def value_cyclotomic(n, k):
    _check(n, k)
    d, m = k - 1, n - 1
    ring = CyclotomicRing(d)
    vs = [ring.v(j) for j in range(d)]
    result = ring.one
    for mu in multiplicity_vectors(d, m):
        count = factorial(m)
        for e in mu:
            count //= factorial(e)
        result = ring.mul(result, ring.power(factor_cyclotomic(ring, vs, mu, m), count))
    return (-1) ** m * ring.rational_value(result)


def real_v(d, j):
    """v_j as a real number: (1 + zeta^j)^d = (-1)^j (2 cos(pi j / d))^d."""
    return (-1) ** j * (2 * cos(pi * j / d)) ** d


def value_float(n, k):
    """Sign and log10 of the absolute value of the product, in floating point."""
    from math import log10

    _check(n, k)
    d, m = k - 1, n - 1
    v = [real_v(d, j) for j in range(d)]
    sign, logabs = (-1) ** m, 0.0
    for mu in multiplicity_vectors(d, m):
        count = factorial(m)
        for e in mu:
            count //= factorial(e)
        full = 1.0
        for j in range(d):
            full *= v[j] ** mu[j]
        factor = m * full - sum(mu[j] * full / v[j] for j in range(d) if mu[j])
        if factor == 0:
            return 0, float("-inf")
        if factor < 0 and count % 2:
            sign = -sign
        logabs += count * log10(abs(factor))
    return sign, logabs


# ---------------------------------------------------------------------------
# Vanishing
# ---------------------------------------------------------------------------

def orbit_traces(k):
    """For even k: {g: T_g} with T_g = sum_{j in O_g} (1 - 1/v_j), g a proper divisor of d.

    These are integers.  (The class of j = 0 has 1 - 1/v_0 = 1 - 2^-d > 0.)
    """
    d = k - 1
    ring = CyclotomicRing(d)
    traces = {}
    for g, js in orbit_classes(d).items():
        if g == d:
            continue
        total = ring.zero
        for j in js:
            total = ring.add(total, ring.sub(ring.one, ring.inv_v(j)))
        traces[g] = ring.rational_value(total)
    return traces


def predicted_never_vanishes(k):
    """Theorem C: for even k the hyperdeterminant is nonzero for every n >= 2
    iff k - 1 is 1 or a prime congruent to 3 mod 4."""
    d = k - 1
    if d == 1:
        return True
    is_prime = d > 1 and all(d % q for q in range(2, int(d ** 0.5) + 1))
    return is_prime and d % 4 == 3


def orbit_constant_zero(k):
    """For even k with some T_g < 0: explicit multiplicities giving a zero factor.

    Returns (n, mu) where mu is a multiplicity vector of total n-1 with
    sum_j mu_j (1 - 1/v_j) = 0, built from j = 0 and one full class O_g:
        a (1 - 2^-d) + c T_g = 0.
    The n returned is the smallest obtainable this way (not necessarily the
    smallest n at which the hyperdeterminant vanishes).
    """
    from math import gcd

    d = k - 1
    classes = orbit_classes(d)
    best = None
    for g, t in orbit_traces(k).items():
        if t >= 0:
            continue
        # a (2^d - 1) = c * |t| * 2^d
        common = gcd(2 ** d - 1, abs(t) * 2 ** d)
        a = abs(t) * 2 ** d // common
        c = (2 ** d - 1) // common
        mu = [0] * d
        mu[0] = a
        for j in classes[g]:
            mu[j] = c
        n = 1 + sum(mu)
        if best is None or n < best[0]:
            best = (n, tuple(mu))
    return best


def relation_basis(k):
    """All rational linear relations among the numbers 1 - 1/v_j.

    v_j = v_{-j} is real, so j runs over the representatives 0, 1, ..., (d-1)/2.
    Returns (reps, basis): basis is a list of primitive integer vectors nu, one
    per dimension of the solution space of  sum_r nu_r (1 - 1/v_r) = 0.
    A factor of the product formula for n vertices vanishes iff some
    non-negative integer solution nu has  sum_r nu_r = n - 1.
    """
    from fractions import Fraction
    from math import gcd, lcm

    d = k - 1
    ring = CyclotomicRing(d)
    reps = list(range((d - 1) // 2 + 1))
    columns = [ring.from_int(2 ** d - 1)]
    for j in reps[1:]:
        columns.append(ring.scale(ring.sub(ring.one, ring.inv_v(j)), 2 ** d))
    rows = [[Fraction(col[t]) for col in columns] for t in range(ring.degree)]
    # reduced row echelon form
    pivots = []
    r = 0
    ncols = len(columns)
    for c in range(ncols):
        pivot = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        lead = rows[r][c]
        rows[r] = [x / lead for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                factor = rows[i][c]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
        if r == len(rows):
            break
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        vec = [Fraction(0)] * ncols
        vec[f] = Fraction(1)
        for row_index, c in enumerate(pivots):
            vec[c] = -rows[row_index][f]
        scale = lcm(*[x.denominator for x in vec])
        ints = [int(x * scale) for x in vec]
        common = 0
        for x in ints:
            common = gcd(common, x)
        ints = [x // common for x in ints]
        basis.append(tuple(ints))
    return reps, basis


def zero_factor_check(k, mu):
    """Exact check that sum_j mu_j (1 - 1/v_j) = 0, i.e. that the factor of the
    multiplicity vector mu vanishes (cleared of the denominator 2^d of 1/v_0)."""
    d = k - 1
    ring = CyclotomicRing(d)
    total = ring.from_int(mu[0] * (2 ** d - 1))
    for j in range(1, d):
        if mu[j]:
            term = ring.sub(ring.one, ring.inv_v(j))
            total = ring.add(total, ring.scale(term, mu[j] * 2 ** d))
    return ring.is_zero(total)
