"""Sparse multivariate polynomials with integer coefficients.

A polynomial in n variables is a dict {exponent tuple of length n: int}.
"""
from itertools import combinations_with_replacement
from math import factorial

from .trees import edge_sides, steiner_distance


def padd(p, q, sign=1):
    r = dict(p)
    for m, c in q.items():
        c = r.get(m, 0) + sign * c
        if c:
            r[m] = c
        else:
            r.pop(m, None)
    return r


def pscale(p, a):
    return {m: a * c for m, c in p.items()} if a else {}


def pmul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            c = r.get(m, 0) + c1 * c2
            if c:
                r[m] = c
            else:
                r.pop(m, None)
    return r


def ppow(p, e, nvars):
    r = {tuple([0] * nvars): 1}
    for _ in range(e):
        r = pmul(r, p)
    return r


def linear(coeffs):
    """The linear form sum_i coeffs[i] * x_i."""
    n = len(coeffs)
    p = {}
    for i, c in enumerate(coeffs):
        if c:
            m = [0] * n
            m[i] = 1
            p[tuple(m)] = c
    return p


def partial(p, i):
    r = {}
    for m, c in p.items():
        if m[i]:
            mm = list(m)
            mm[i] -= 1
            r[tuple(mm)] = c * m[i]
    return r


def compose_linear(p, P):
    """p(P y): substitute x_i = sum_j P[i][j] * y_j."""
    n = len(P)
    lin = [linear(P[i]) for i in range(n)]
    powers = [{0: {tuple([0] * n): 1}} for _ in range(n)]

    def power(i, e):
        cache = powers[i]
        if e not in cache:
            cache[e] = pmul(power(i, e - 1), lin[i])
        return cache[e]

    r = {}
    for m, c in p.items():
        term = {tuple([0] * n): c}
        for i, e in enumerate(m):
            if e:
                term = pmul(term, power(i, e))
        r = padd(r, term)
    return r


def evaluate(p, x):
    """Value of p at the point x (any ring elements supporting * and +)."""
    total = 0
    for m, c in p.items():
        term = c
        for xi, e in zip(x, m):
            for _ in range(e):
                term = term * xi
        total = total + term
    return total


# ---------------------------------------------------------------------------
# Steiner k-forms
# ---------------------------------------------------------------------------

def steiner_form_definition(edges, n, k):
    """f_T(x) = sum over all k-tuples (v_1..v_k) of d_T(v_1..v_k) x_{v_1}...x_{v_k},

    built from the definition: every entry of the order-k hypermatrix is the
    Steiner distance (computed by pruning) of the set of its indices.
    """
    form = {}
    cache = {}
    kfact = factorial(k)
    for multiset in combinations_with_replacement(range(n), k):
        support = frozenset(multiset)
        if support not in cache:
            cache[support] = steiner_distance(edges, n, support)
        dist = cache[support]
        if not dist:
            continue
        expo = [0] * n
        for v in multiset:
            expo[v] += 1
        ntuples = kfact
        for e in expo:
            ntuples //= factorial(e)
        form[tuple(expo)] = dist * ntuples
    return form


def steiner_form_edges(edges, n, k):
    """sum over edges e of  s^k - a_e^k - b_e^k  (Lemma 1 of the write-up)."""
    s_k = ppow(linear([1] * n), k, n)
    form = {}
    for side_a, side_b in edge_sides(edges, n):
        a_k = ppow(linear([1 if v in side_a else 0 for v in range(n)]), k, n)
        b_k = ppow(linear([1 if v in side_b else 0 for v in range(n)]), k, n)
        form = padd(form, s_k)
        form = padd(form, a_k, -1)
        form = padd(form, b_k, -1)
    return form


def canonical_form_poly(n, k):
    """G_{n,k}(y) = sum_{i=1}^{n-1} [ y_0^k - y_i^k - (y_0 - y_i)^k ]."""
    form = {}
    y0 = [1] + [0] * (n - 1)
    y0_k = ppow(linear(y0), k, n)
    for i in range(1, n):
        yi = [0] * n
        yi[i] = 1
        diff = list(y0)
        diff[i] = -1
        form = padd(form, y0_k)
        form = padd(form, ppow(linear(yi), k, n), -1)
        form = padd(form, ppow(linear(diff), k, n), -1)
    return form


def gradient_system(form, n, k):
    """The n forms (1/k) d f / d x_v of degree k-1, i.e. the system S x^{k-1}."""
    system = []
    for v in range(n):
        d = partial(form, v)
        assert all(c % k == 0 for c in d.values())
        system.append({m: c // k for m, c in d.items()})
    return system
