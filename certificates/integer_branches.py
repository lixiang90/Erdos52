"""Rational forms and exact reconstruction of nonnegative multipliers.

All inequalities are of the form r(x) >= 0. See maximum_branches.py
for the branch checker and the optional certificate search.
"""

from fractions import Fraction as F
from math import gcd, lcm
from collections import defaultdict


class Form:
    """Sparse affine linear form, with the empty string for the constant."""

    def __init__(self, x=0):
        if isinstance(x, str):
            self.d = {x: F(1)}
        elif isinstance(x, dict):
            self.d = {k: v for k, v in x.items() if v}
        elif isinstance(x, Form):
            self.d = x.d
        elif isinstance(x, (int, F)):
            self.d = {"": F(x)} if x else {}
        else:
            raise TypeError(x)

    def __add__(self, other):
        d = self.d.copy()
        for k, v in Form(other).d.items():
            d[k] = d.get(k, 0) + v
        return Form(d)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + -Form(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, c):
        if not isinstance(c, (int, F)):
            raise TypeError(c)
        return Form({k: v * c for k, v in self.d.items()})

    __rmul__ = __mul__

    def __truediv__(self, c):
        return self * F(1, c)

    def __repr__(self):
        return " ".join(f"{v}*{k}" for k, v in sorted(self.d.items())) or "0"

    def primitive(self):
        a = lcm(*(v.denominator for v in self.d.values()))
        b = gcd(*(int(a * v) for v in self.d.values())) or 1
        return tuple(sorted((k, int(v * a) // b) for k, v in self.d.items()))


class System:
    def __init__(self):
        self.rows, self.clauses, self.names, self._idx = [], [], [], {}

    def idx(self, row):
        row = Form(row)
        key = row.primitive()
        if key not in self._idx:
            self._idx[key] = len(self.rows)
            self.rows.append(row)
        return self._idx[key]

    def add(self, *rows, label=""):
        """At least one of the rows is nonnegative."""
        if not rows:
            raise ValueError("empty clause")
        self.clauses.append(tuple(dict.fromkeys(map(self.idx, rows))))
        self.names.append(label)

    def singles(self):
        return {a[0] for a in self.clauses if len(a) == 1}


def exact_ray(rows, ids):
    """Solve sum(c_i r_i) = -1 using sparse rational elimination."""
    # Equations are indexed by variables and by the constant term.
    eq = defaultdict(dict)
    for i in ids:
        for k, v in rows[i].primitive():
            eq[k][i] = F(v)
    rhs = {"": F(-1)}
    pivots = []
    while eq:
        k = min(eq, key=lambda r: len(eq[r]))
        row = eq.pop(k)
        val = rhs.pop(k, 0)
        if not row:
            if val:
                return None
            continue
        i = min(row, key=lambda i: abs(row[i]))
        z = row.pop(i)
        row = {j: w / z for j, w in row.items()}
        val /= z
        pivots.append((i, row, val))
        for other, d in eq.items():
            m = d.pop(i, 0)
            if not m:
                continue
            rhs[other] = rhs.get(other, 0) - m * val
            for j, w in row.items():
                d[j] = d.get(j, 0) - m * w
                if not d[j]:
                    del d[j]
    if rhs:
        return None
    sol = {}
    for i, row, v in reversed(pivots):
        sol[i] = v - sum(w * sol.get(j, 0) for j, w in row.items())
    if any(v < 0 for v in sol.values()) or not sol:
        return None
    den = lcm(*(v.denominator for v in sol.values()))
    return ["false"] + [[i, int(v * den)] for i, v in sorted(sol.items()) if v]
