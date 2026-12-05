"""Exact determinants of integer matrices."""


def det_bareiss(matrix):
    """Determinant of a square integer matrix by fraction-free elimination.

    Every division is exact (Bareiss), so only Python integers are used.
    """
    n = len(matrix)
    if n == 0:
        return 1
    a = [list(row) for row in matrix]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        pivot = a[k][k]
        pivot_tail = a[k][k + 1:]
        for i in range(k + 1, n):
            row = a[i]
            lead = row[k]
            if lead:
                a[i] = [0] * (k + 1) + [
                    (x * pivot - lead * y) // prev for x, y in zip(row[k + 1:], pivot_tail)
                ]
            elif pivot != prev:
                a[i] = [0] * (k + 1) + [(x * pivot) // prev for x in row[k + 1:]]
        prev = pivot
    return sign * a[n - 1][n - 1]


def det_mod(matrix, p):
    """Determinant modulo a prime p (pure Python, Gaussian elimination)."""
    n = len(matrix)
    a = [[x % p for x in row] for row in matrix]
    det = 1
    for k in range(n):
        swap = next((i for i in range(k, n) if a[i][k]), None)
        if swap is None:
            return 0
        if swap != k:
            a[k], a[swap] = a[swap], a[k]
            det = -det
        pivot = a[k][k]
        det = det * pivot % p
        inv = pow(pivot, -1, p)
        pivot_tail = a[k][k + 1:]
        for i in range(k + 1, n):
            row = a[i]
            if row[k]:
                factor = row[k] * inv % p
                a[i] = [0] * (k + 1) + [
                    (x - factor * y) % p for x, y in zip(row[k + 1:], pivot_tail)
                ]
    return det % p


def det_mod_numpy(matrix, p):
    """Determinant modulo a prime p < 2**31 with numpy (for the large spot checks)."""
    import numpy as np

    a = np.array([[x % p for x in row] for row in matrix], dtype=np.int64)
    n = a.shape[0]
    det = 1
    for k in range(n):
        column = a[k:, k]
        nonzero = np.flatnonzero(column)
        if nonzero.size == 0:
            return 0
        swap = k + int(nonzero[0])
        if swap != k:
            a[[k, swap]] = a[[swap, k]]
            det = -det
        pivot = int(a[k, k])
        det = det * pivot % p
        inv = pow(pivot, -1, p)
        rows = k + 1 + np.flatnonzero(a[k + 1:, k])
        if rows.size:
            factors = (a[rows, k] * inv) % p
            a[rows, k:] = (a[rows, k:] - factors[:, None] * a[k, k:][None, :]) % p
    return det % p
