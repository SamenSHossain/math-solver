"""Exact arithmetic in Z[zeta_d], zeta_d = exp(2 pi i / d).

Elements are tuples of phi(d) integers: coordinates in the basis
1, zeta, ..., zeta^(phi(d)-1).  Everything needed by the write-up lives in the
ring of integers, so no fractions occur.
"""
import cmath
from math import gcd


def _poly_divmod_exact(num, den):
    """Quotient of integer polynomials (coefficient lists, low degree first); den monic."""
    num = list(num)
    quotient = [0] * (len(num) - len(den) + 1)
    for shift in range(len(num) - len(den), -1, -1):
        c = num[shift + len(den) - 1]
        quotient[shift] = c
        if c:
            for i, b in enumerate(den):
                num[shift + i] -= c * b
    assert not any(num), "division was not exact"
    return quotient


_PHI_CACHE = {}


def cyclotomic_polynomial(n):
    """Coefficients of Phi_n (low degree first)."""
    if n not in _PHI_CACHE:
        poly = [-1] + [0] * (n - 1) + [1]
        for e in range(1, n):
            if n % e == 0:
                poly = _poly_divmod_exact(poly, cyclotomic_polynomial(e))
        _PHI_CACHE[n] = poly
    return _PHI_CACHE[n]


class CyclotomicRing:
    def __init__(self, d):
        self.d = d
        self.phi = cyclotomic_polynomial(d)
        self.degree = len(self.phi) - 1
        self.zero = tuple([0] * self.degree)
        self.one = self.from_int(1)
        # zeta^e for 0 <= e < d, reduced
        self._zeta = []
        current = [1] + [0] * (self.degree - 1) if self.degree > 0 else []
        for _ in range(d):
            self._zeta.append(tuple(current))
            current = self._times_zeta(current)

    def _times_zeta(self, a):
        if self.degree == 1:  # d = 1 or 2: zeta = +-1
            return [-self.phi[0] * a[0]]
        top = a[-1]
        shifted = [0] + list(a[:-1])
        if top:
            for i in range(self.degree):
                shifted[i] -= top * self.phi[i]
        return shifted

    def from_int(self, c):
        return tuple([c] + [0] * (self.degree - 1))

    def zeta(self, e):
        return self._zeta[e % self.d]

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def scale(self, a, c):
        return tuple(c * x for x in a)

    def mul(self, a, b):
        # multiply as polynomials in zeta, folding exponents modulo d (zeta^d = 1) ...
        d, degree = self.d, self.degree
        folded = [0] * d
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        folded[(i + j) % d] += x * y
        # ... then rewrite zeta^e for e >= phi(d) in the basis 1, ..., zeta^(phi(d)-1)
        out = folded[:degree]
        for e in range(degree, d):
            c = folded[e]
            if c:
                for t, w in enumerate(self._zeta[e]):
                    if w:
                        out[t] += c * w
        return tuple(out)

    def power(self, a, e):
        result = self.one
        base = a
        while e:
            if e & 1:
                result = self.mul(result, base)
            base = self.mul(base, base)
            e >>= 1
        return result

    def is_zero(self, a):
        return not any(a)

    def is_rational(self, a):
        return not any(a[1:])

    def rational_value(self, a):
        assert self.is_rational(a), "element is not rational"
        return a[0]

    def to_complex(self, a):
        z = cmath.exp(2j * cmath.pi / self.d)
        return sum(c * z ** i for i, c in enumerate(a))

    # -- the numbers of the write-up ---------------------------------------
    def v(self, j):
        """v_j = (1 + zeta^j)^d."""
        return self.power(self.add(self.one, self.zeta(j)), self.d)

    def inv_one_plus_zeta(self, j):
        """1 / (1 + zeta^j) for j != 0 mod d, d odd:  -(w + w^3 + ... + w^(d-2)), w = zeta^j."""
        assert self.d % 2 == 1 and j % self.d != 0
        total = self.zero
        for i in range(1, self.d - 1, 2):
            total = self.add(total, self.zeta(i * j))
        return self.scale(total, -1)

    def inv_v(self, j):
        """1 / v_j for j != 0 mod d (an algebraic integer)."""
        return self.power(self.inv_one_plus_zeta(j), self.d)


def orbit_classes(d):
    """The sets O_g = { j in Z_d : gcd(j, d) = g } for the divisors g of d (O_d = {0})."""
    classes = {}
    for j in range(d):
        classes.setdefault(gcd(j, d) if j else d, []).append(j)
    return classes
