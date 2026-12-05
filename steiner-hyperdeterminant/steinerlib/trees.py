"""Trees, and Steiner distance computed straight from its definition.

A tree on vertices 0..n-1 is a list of n-1 edges (u, v).

``steiner_distance`` deliberately does NOT use the "count the edges that
separate the set" characterisation that the proof relies on.  It prunes leaves
that are not in the set until none is left and counts the surviving edges,
i.e. it builds the minimal subtree containing the set.  The proof's
characterisation is then checked against it.
"""
from itertools import product


def prufer_to_tree(seq, n):
    """Labeled tree on 0..n-1 from a Pruefer sequence of length n-2."""
    if n == 1:
        return []
    if n == 2:
        return [(0, 1)]
    degree = [1] * n
    for a in seq:
        degree[a] += 1
    edges = []
    for a in seq:
        leaf = min(v for v in range(n) if degree[v] == 1)
        edges.append((min(leaf, a), max(leaf, a)))
        degree[leaf] -= 1
        degree[a] -= 1
    u, v = [w for w in range(n) if degree[w] == 1]
    edges.append((u, v))
    return edges


def all_labeled_trees(n):
    """All n^(n-2) labeled trees on 0..n-1."""
    if n <= 2:
        yield prufer_to_tree((), n)
        return
    for seq in product(range(n), repeat=n - 2):
        yield prufer_to_tree(seq, n)


def adjacency(edges, n):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def _centers(adj):
    n = len(adj)
    if n <= 2:
        return list(range(n))
    degree = [len(a) for a in adj]
    leaves = [v for v in range(n) if degree[v] == 1]
    remaining = n
    while remaining > 2:
        remaining -= len(leaves)
        new = []
        for leaf in leaves:
            for w in adj[leaf]:
                degree[w] -= 1
                if degree[w] == 1:
                    new.append(w)
            degree[leaf] = 0
        leaves = new
    return leaves


def _ahu(adj, root, parent):
    return "(" + "".join(sorted(_ahu(adj, c, root) for c in adj[root] if c != parent)) + ")"


def canonical_form(edges, n):
    """Isomorphism invariant of an unrooted tree (AHU code from its centre)."""
    adj = adjacency(edges, n)
    return min(_ahu(adj, c, -1) for c in _centers(adj))


def all_unlabeled_trees(n):
    """One labeled representative of every isomorphism class of trees on n vertices."""
    seen = {}
    for edges in all_labeled_trees(n):
        key = canonical_form(edges, n)
        if key not in seen:
            seen[key] = edges
    return [seen[key] for key in sorted(seen)]


def path(n):
    return [(i, i + 1) for i in range(n - 1)]


def star(n, center=0):
    return [(min(center, v), max(center, v)) for v in range(n) if v != center]


def steiner_distance(edges, n, vertices):
    """Number of edges of the smallest connected subgraph containing ``vertices``.

    Computed by pruning: repeatedly delete a leaf that is not in the set.
    """
    keep = set(vertices)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    alive = [True] * n
    stack = [v for v in range(n) if len(adj[v]) <= 1 and v not in keep]
    while stack:
        v = stack.pop()
        if not alive[v]:
            continue
        alive[v] = False
        for w in adj[v]:
            adj[w].discard(v)
            if alive[w] and len(adj[w]) <= 1 and w not in keep:
                stack.append(w)
        adj[v] = set()
    return sum(len(adj[v]) for v in range(n) if alive[v]) // 2


def edge_sides(edges, n):
    """For every edge e, the vertex set of one component of T - e (and of the other)."""
    adj = adjacency(edges, n)
    out = []
    for u, v in edges:
        side = {u}
        stack = [u]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if b not in side and not (a == u and b == v):
                    side.add(b)
                    stack.append(b)
        out.append((frozenset(side), frozenset(range(n)) - side))
    return out


def rooted_subtrees(edges, n, root):
    """parent[] and, for each vertex v, the vertex set of the subtree hanging at v."""
    adj = adjacency(edges, n)
    parent = [-1] * n
    order = [root]
    for a in order:
        for b in adj[a]:
            if b != parent[a]:
                parent[b] = a
                order.append(b)
    sub = [{v} for v in range(n)]
    for a in reversed(order):
        if parent[a] >= 0:
            sub[parent[a]] |= sub[a]
    return parent, sub
