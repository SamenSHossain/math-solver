"""Explicit complex nullvectors of Steiner distance hypermatrices.

For k = 6 (d = 5) the gradient system has a nonzero solution over Q(zeta_5)
whenever 350 | n - 1.  In the coordinates y_0 = s (sum of all entries) and
y_e = a_e (sum over one side of the edge e) it is

    y_0 = 2,   y_e in { 1 (288 t times),  2/(1+zeta) (31 t times),  2/(1+zeta^2) (31 t times) }.

``path_gradient`` evaluates S x^{k-1} for a path directly from the entries of
the hypermatrix, which for a path are max(indices) - min(indices); it is checked
against brute-force summation over all (k-1)-tuples in the test-suite.
``tree_gradient`` uses the edge formula of Lemma 1 and works for any tree.
"""
from itertools import product

from .cyclo import CyclotomicRing
from .trees import edge_sides, rooted_subtrees


def k6_side_sums(ring, t=1, seed=None):
    """The n-1 = 350 t values y_e (scaled so that y_0 = 2), as elements of Z[zeta_5].

    Any assignment of the values to the edges works; ``seed`` shuffles them.
    """
    assert ring.d == 5
    one = ring.one
    two_over_1_plus_zeta = ring.scale(ring.inv_one_plus_zeta(1), 2)
    two_over_1_plus_zeta2 = ring.scale(ring.inv_one_plus_zeta(2), 2)
    values = [one] * (288 * t) + [two_over_1_plus_zeta] * (31 * t) + [two_over_1_plus_zeta2] * (31 * t)
    if seed is not None:
        import random

        random.Random(seed).shuffle(values)
    return values


def vector_for_path(ring, side_sums, total):
    """x on the path 0-1-...-(n-1) whose prefix sums are side_sums[0..n-2] and whose total is ``total``."""
    prefix = list(side_sums) + [total]
    x = [prefix[0]]
    for v in range(1, len(prefix)):
        x.append(ring.sub(prefix[v], prefix[v - 1]))
    return x


def vector_for_tree(ring, edges, n, root, side_sums, total):
    """x on a rooted tree whose subtree sums are prescribed.

    side_sums[i] is the sum over the subtree hanging below the i-th non-root
    vertex (in increasing vertex order); the sum over everything is ``total``.
    x_v = (subtree sum at v) - (subtree sums at the children of v).
    """
    parent, _ = rooted_subtrees(edges, n, root)
    non_root = [v for v in range(n) if v != root]
    sub_sum = {root: total}
    for v, value in zip(non_root, side_sums):
        sub_sum[v] = value
    x = [sub_sum[v] for v in range(n)]
    for v in non_root:
        x[parent[v]] = ring.sub(x[parent[v]], sub_sum[v])
    return x


def path_gradient(ring, x, k):
    """(S x^{k-1})_v for the path 0-1-...-(n-1), from S_{v_1..v_k} = max(v_i) - min(v_i).

    sum over (k-1)-tuples of max(v, tuple) * prod x  =  sum_t t * (W_t - W_{t-1}),
    where W_t = (x_0 + ... + x_t)^(k-1) for t >= v and W_t = 0 for t < v is the
    weighted number of tuples with max(v, tuple) <= t.  Symmetrically for min.
    """
    n = len(x)
    d = k - 1
    prefix_pow, running = [], ring.zero
    for v in range(n):
        running = ring.add(running, x[v])
        prefix_pow.append(ring.power(running, d))
    suffix_pow, running = [None] * n, ring.zero
    for v in range(n - 1, -1, -1):
        running = ring.add(running, x[v])
        suffix_pow[v] = ring.power(running, d)
    out = []
    for v in range(n):
        max_part = ring.scale(prefix_pow[v], v)
        for t in range(v + 1, n):
            max_part = ring.add(max_part, ring.scale(ring.sub(prefix_pow[t], prefix_pow[t - 1]), t))
        min_part = ring.scale(suffix_pow[v], v)
        for t in range(v - 1, -1, -1):
            min_part = ring.add(min_part, ring.scale(ring.sub(suffix_pow[t], suffix_pow[t + 1]), t))
        out.append(ring.sub(max_part, min_part))
    return out


def path_gradient_bruteforce(ring, x, k):
    """The same sum, term by term over all (k-1)-tuples (small n only)."""
    n = len(x)
    out = []
    for v in range(n):
        total = ring.zero
        for tup in product(range(n), repeat=k - 1):
            dist = max(v, *tup) - min(v, *tup)
            if dist:
                term = ring.one
                for i in tup:
                    term = ring.mul(term, x[i])
                total = ring.add(total, ring.scale(term, dist))
        out.append(total)
    return out


def tree_gradient(ring, edges, n, x, k):
    """(S x^{k-1})_v = sum over edges e of [ s^(k-1) - (sum of x over the side of e containing v)^(k-1) ]."""
    d = k - 1
    s = ring.zero
    for value in x:
        s = ring.add(s, value)
    s_pow = ring.power(s, d)
    out = [ring.zero] * n
    for side_a, side_b in edge_sides(edges, n):
        a = ring.zero
        for v in side_a:
            a = ring.add(a, x[v])
        a_pow = ring.power(a, d)
        b_pow = ring.power(ring.sub(s, a), d)
        da = ring.sub(s_pow, a_pow)
        db = ring.sub(s_pow, b_pow)
        for v in side_a:
            out[v] = ring.add(out[v], da)
        for v in side_b:
            out[v] = ring.add(out[v], db)
    return out


def tree_gradient_bruteforce(ring, edges, n, x, k):
    """(S x^{k-1})_v term by term from Steiner distances computed by pruning (small n only)."""
    from .trees import steiner_distance

    cache = {}
    out = []
    for v in range(n):
        total = ring.zero
        for tup in product(range(n), repeat=k - 1):
            key = frozenset((v,) + tup)
            if key not in cache:
                cache[key] = steiner_distance(edges, n, key)
            dist = cache[key]
            if dist:
                term = ring.one
                for i in tup:
                    term = ring.mul(term, x[i])
                total = ring.add(total, ring.scale(term, dist))
        out.append(total)
    return out
