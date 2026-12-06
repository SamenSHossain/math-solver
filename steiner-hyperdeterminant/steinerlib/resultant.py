"""Macaulay's formula for the resultant of n forms of the same degree d in n variables.

Res(F_1, ..., F_n) = det(M) / det(M'), where the rows and columns of M are
indexed by the monomials of degree rho = n(d-1)+1, the row of a monomial m is
(m / x_i^d) * F_i for the smallest i with x_i^d | m, and M' keeps the rows and
columns of the monomials divisible by x_i^d for at least two i ("non-reduced").
With rows and columns in the same order the identity det(M) = Res * det(M')
holds with sign +, as the specialisation F_i = x_i^d (M = identity) shows; this
is the normalisation Res(x_1^d, ..., x_n^d) = 1 used for hyperdeterminants.

Macaulay's denominator det(M') can vanish for special systems.  The resultant
of forms of equal degree is unchanged by a linear change of variables of
determinant 1 and by replacing the forms with linear combinations of
determinant 1, so the system is first "shaken" by such transformations; if the
denominator still vanishes another shake is tried.
"""
import random

from .linalg import det_bareiss, det_mod, det_mod_numpy
from .poly import compose_linear, padd, pscale


def monomials(n, degree):
    if n == 1:
        return [(degree,)]
    out = []
    for first in range(degree, -1, -1):
        for rest in monomials(n - 1, degree - first):
            out.append((first,) + rest)
    return out


def macaulay_matrices(system, n, d):
    """Dense integer matrices (M, M') of Macaulay's formula."""
    rho = n * (d - 1) + 1
    mons = monomials(n, rho)
    index = {m: i for i, m in enumerate(mons)}
    size = len(mons)
    big = []
    nonreduced = []
    for row_number, m in enumerate(mons):
        divisible = [i for i in range(n) if m[i] >= d]
        assert divisible, "pigeonhole: some x_i^d divides every monomial of degree rho"
        i = divisible[0]
        if len(divisible) > 1:
            nonreduced.append(row_number)
        shift = list(m)
        shift[i] -= d
        row = [0] * size
        for mm, c in system[i].items():
            row[index[tuple(a + b for a, b in zip(shift, mm))]] += c
        big.append(row)
    small = [[big[r][c] for c in nonreduced] for r in nonreduced]
    return big, small


def random_unimodular(n, rng, shears=None):
    """An integer matrix of determinant 1: a product of elementary shears."""
    shears = 3 * n if shears is None else shears
    mat = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    if n == 1:
        return mat
    for _ in range(shears):
        i, j = rng.sample(range(n), 2)
        c = rng.choice((-1, 1))
        mat[i] = [a + c * b for a, b in zip(mat[i], mat[j])]
    return mat


def shake(system, n, rng):
    """Q * (F o P) for random integer matrices P, Q of determinant 1."""
    P = random_unimodular(n, rng)
    Q = random_unimodular(n, rng)
    moved = [compose_linear(f, P) for f in system]
    out = []
    for i in range(n):
        g = {}
        for j in range(n):
            if Q[i][j]:
                g = padd(g, pscale(moved[j], Q[i][j]))
        out.append(g)
    return out


def resultant(system, n, d, seed=0, shake_first=False, max_tries=20):
    """Exact resultant of n integer forms of degree d in n variables."""
    rng = random.Random(seed)
    current = shake(system, n, rng) if shake_first else system
    for _ in range(max_tries):
        big, small = macaulay_matrices(current, n, d)
        denominator = det_bareiss(small)
        if denominator != 0:
            numerator = det_bareiss(big)
            quotient, remainder = divmod(numerator, denominator)
            assert remainder == 0, "Macaulay quotient must be exact"
            return quotient
        current = shake(system, n, rng)
    raise RuntimeError(
        "Macaulay's denominator vanished for every shake tried; this happens when the system has "
        "infinitely many projective zeros (then the resultant is 0, but the quotient is 0/0)"
    )


def resultant_mod(system, n, d, p, seed=0, use_numpy=True, max_tries=20):
    """Resultant modulo a prime p (numerator and denominator reduced mod p)."""
    rng = random.Random(seed)
    current = system
    det = det_mod_numpy if use_numpy else det_mod
    for _ in range(max_tries):
        big, small = macaulay_matrices(current, n, d)
        denominator = det(small, p)
        if denominator != 0:
            return det(big, p) * pow(denominator, -1, p) % p
        current = shake(system, n, rng)
    raise RuntimeError("Macaulay denominator vanished modulo p for every shake tried")
