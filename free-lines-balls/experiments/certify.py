#!/usr/bin/env python3
"""Rational certificates for examples in PROOF.md, using only the standard library.

Decimal Newton iteration proposes the center of each box. All acceptance tests,
including the inverse, derivative enclosure and strict clearance, use exact
rational arithmetic in the *unscaled* line chart (a,b,c,d).
"""
from argparse import ArgumentParser
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Ball:
    """Rational midpoint and absolute error bound for one scalar."""

    __slots__ = ("m", "r")

    def __init__(self, m, r=0):
        self.m, self.r = m, r

    def __add__(self, b):
        if isinstance(b, Ball):
            return Ball(self.m + b.m, self.r + b.r)
        return Ball(self.m + b, self.r)

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.m, self.r)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, Ball):
            return Ball(self.m*b.m,
                        abs(self.m)*b.r + self.r*abs(b.m) + self.r*b.r)
        return Ball(self.m*b, self.r*abs(b))

    __rmul__ = __mul__

    def bound(self):
        return abs(self.m) + self.r

    def lower(self):
        return self.m - self.r


def system(p, line):
    """Minimize over x on (x,a+bx,c+dx), multiplying by 1+b²+d²."""
    x, y, z = p
    a, b, c, d = line
    Y, Z = a + b*x - y, c + d*x - z
    den = 1 + b*b + d*d
    h = b*Y + d*Z
    sq = Y*Y + Z*Z - 1
    A, C = 2*(den*Y - h*b), 2*(den*Z - h*d)
    return den*sq - h*h, [A, x*A + 2*(b*sq - h*Y), C, x*C + 2*(d*sq - h*Z)]


def inverse(rows):
    a = [list(row) + [Q(i == j) if isinstance(row[0], Q) else D(int(i == j))
                      for j in range(4)] for i, row in enumerate(rows)]
    for j in range(4):
        k = max(range(j, 4), key=lambda k: abs(a[k][j]))
        a[j], a[k] = a[k], a[j]
        p = a[j][j]
        check(p != 0, "singular midpoint Jacobian")
        a[j] = [x/p for x in a[j]]
        for k in range(4):
            if k != j:
                a[k] = [x - a[k][j]*y for x, y in zip(a[k], a[j])]
    return [row[4:] for row in a]


def dot(r, c):
    return sum(x*y for x, y in zip(r, c))


def decimal(x):
    return D(x.numerator)/x.denominator


def candidate(points, z, digits=70):
    p = [tuple(map(decimal, t)) for t in points]
    l = list(map(decimal, z))
    for _ in range(14):
        values, jacobian = zip(*(system(x, l) for x in p))
        dx = [dot(row, values) for row in inverse(jacobian)]
        l = [x - d for x, d in zip(l, dx)]
        if max(map(abs, dx)) < D(1).scaleb(-digits-2):
            break
    return tuple(Q(x.quantize(D(1).scaleb(-digits))) for x in l)


def clearance(p, labels, box):
    """Strict lower bounds on squared distance minus one for all other balls."""
    numerators = {j: system(x, box)[0].lower() for j, x in p.items() if j not in labels}
    check(all(v > 0 for v in numerators.values()), "possible obstruction")
    # Divide by an upper bound on the positive denominator for squared distance.
    den = (1 + box[1]*box[1] + box[3]*box[3]).bound()
    return {j: v/den for j, v in numerators.items()}


def verify(p, labels, m, radius):
    # For B = DF(m)^(-1), the iteration l -> l - B F(l) has row sum
    # at most rho throughout the box. It maps the box into its interior.
    values, deriv = zip(*(system(p[i], m) for i in labels))
    check(all(isinstance(v, Q) for v in values), "rational test required")
    B = inverse(deriv)
    box = [Ball(z, radius) for z in m]
    bounds = [system(p[i], box)[1] for i in labels]
    rho = max(sum((int(i == j) - dot(row, col)).bound()
                  for j, col in enumerate(zip(*bounds))) for i, row in enumerate(B))
    step = max(abs(dot(row, values)) for row in B)
    check(rho < 1 and step + rho*radius < radius, "contraction test failed")
    # DF at the unique fixed point is nonsingular, since ||I - B DF|| < 1.
    bounds = clearance(p, labels, box)
    return rho, min(bounds.values(), default=None)


def example(a, b, c, L):
    s = Q(1, 100*(L*max(a,b,c))**2)
    p = {}
    for i in range(1, a+1):
        p[f'A{i}'] = (-L*i, 2-s*s*((4*i)**2+1), 8*s*i)
    for k in range(b+1):
        p[f'B{k}'] = (L*k, 0, 0)
    for j in range(1, c+1):
        p[f'C{j}'] = (1/(s*s), 1, L*j)
    p = {i: tuple(map(Q, t)) for i, t in p.items()}
    for x, y in combinations(p.values(), 2):
        check(sum((u-v)**2 for u,v in zip(x,y)) >= L*L, "insufficient separation")
    return p, s


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('abc', type=int, nargs='*', help="three group parameters, default 3 3 3")
    parser.add_argument('--spacing', type=int, default=4)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--dump', type=Path, help="write rational centers and line boxes to JSON")
    mode.add_argument('--check', type=Path, help="recheck a saved certificate without Newton iteration")
    args = parser.parse_args()
    L = args.spacing
    abc = args.abc or [3,3,3]
    if len(abc) != 3 or min(abc) < 1 or L < 4:
        parser.error("use positive integers a b c, and spacing >= 4")
    a,b,c = abc
    p, s = example(a, b, c, L)
    radius = Q(1, 10**32)
    if args.check:
        saved = json.loads(args.check.read_text())
        centers = {i: tuple(map(Q, t)) for i, t in saved["centers"].items()}
        check(centers == p, "centers do not match these group sizes and spacing")
        radius = Q(saved["radius"])
        check(radius > 0, "box radius must be positive")
        check(len(saved["boxes"]) == 4*a*b*c, "incorrect number of boxes")
    count, maxrho, minexcess = 0, Q(0), None
    data = {"centers": p, "radius": radius, "boxes": []}
    for i, k, j in product(range(1,a+1), range(b), range(1,c+1)):
        labels = (f'B{k}', f'B{k+1}', f'A{i}', f'C{j}')
        boxes = []
        for e, f in product((-1,1), repeat=2):
            if args.check:
                box = saved["boxes"][count]
                check(tuple(box["contacts"]) == labels, "unexpected contact labels")
                check(box["signs"] == [e,f], "unexpected sign choices")
                m = tuple(map(Q, box["midpoint"]))
                check(len(m) == 4, "a line has four chart coordinates")
            else:
                t, v = 4*i+e, L*j+f
                seed = (1-s*s*t*t/2, -s**3*t*v, s*t, s*s*v)
                with localcontext() as ctx:
                    ctx.prec = 115
                    m = candidate([p[x] for x in labels], seed)
            check(e*(m[2]-s*4*i) > radius and f*(m[3]-s*s*L*j) > radius,
                  "box does not certify its prescribed signs")
            rho, excess = verify(p, labels, m, radius)
            for other in boxes:
                check(max(abs(x-y) for x,y in zip(m,other)) > 2*radius, "overlapping boxes")
            boxes.append(m)
            maxrho = max(maxrho, rho)
            if excess is not None:
                minexcess = excess if minexcess is None else min(minexcess,excess)
            count += 1
            if args.dump:
                data["boxes"].append({"contacts":labels,"signs":[e,f],"midpoint":m})
    print(f"{len(p)} unit balls, separation >= {L}, scale {s}")
    print(f"{count} distinct free transverse fourfold tangents certified in disjoint boxes")
    print(f"maximum contraction bound (rounded) {float(maxrho):.6g}")
    if minexcess is not None:
        print(f"minimum lower bound on squared distance minus one (rounded) {float(minexcess):.6g}")
    if args.dump:
        args.dump.write_text(json.dumps(data, indent=2, default=str) + '\n')


if __name__ == '__main__':
    main()
