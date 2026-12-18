#!/usr/bin/env python3
"""Certify two arrangements and their free tangents. GPT-6.3-Astra."""
from argparse import ArgumentParser
import csv
from dataclasses import dataclass
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import cos, radians, sin
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"experiments"))
from certify import Ball, candidate, check, clearance, decimal, dot, verify

R = Q(999, 500)
COS, SIN = Q(112, 113), Q(15, 113)
COMPACT = (12, 15, 21, 24, 30, 33)
LONG = tuple(20**i for i in range(1, 7))
L = Q(3)
COUNTS = {'12': 5, '13': 1, '23': 4, '24': 1, '34': 3,
          '35': 2, '45': 3, '46': 1, '56': 3}
TRANSVERSAL = (Q(3, 4), Q(1, 40), Q(-1, 2), Q(1, 20))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def norm2(a):
    return dot(a, a)


def at(line, x):
    a, b, c, d = line
    return (x, a+b*x, c+d*x)


def foot(line, point):
    a, b, c, d = line
    v = (1, b, d)
    return at(line, dot(sub(point, (0, a, c)), v) / norm2(v))


def centers(stations=COMPACT):
    points = {f"B{k}": (k*L, Q(0), Q(0)) for k in range(4)}
    y, z = R, Q(0)
    for i, x in enumerate(stations, 1):
        points[f"A{i}"] = (Q(x), y, z)
        y, z = COS*y-SIN*z, SIN*y+COS*z
    return points


def geometry(points, long):
    check(list(points) == [f'B{k}' for k in range(4)]+[f'A{i}' for i in range(1, 7)],
          'unexpected labels')
    for p, q in combinations(points.values(), 2):
        check(q[0]-p[0] >= L, 'station spacing')
    check(COS*COS+SIN*SIN == 1 and COS > 0 and 0 < SIN < Q(1, 4),
          'rotation angle must be between 0 and 15 degrees')
    # The half-width delta is acos(R/2). 2 delta < alpha makes the arcs
    # disjoint. Their total angular span is < 6 alpha < pi/2.
    check(0 < R < 2 and R*R/2 - 1 > COS, 'arcs overlap')
    for i in range(1, 7):
        a = points[f'A{i}'][1:]
        check(norm2(a) == R*R, 'radius changed')
        if i > 1:
            b = points[f'A{i-1}'][1:]
            check(dot(a, b) == COS*R*R and b[0]*a[1]-b[1]*a[0] == SIN*R*R,
                  'irregular azimuth')
    if not long:
        for p in points.values():
            check(norm2(sub(at(TRANSVERSAL, p[0]), p)) < 1, 'transversal missed a ball')


def start(k, y, z, t):
    """Use the tangencies at B_k and B_(k+1) to initialize the line chart."""
    M, d = decimal(L*(2*k+1)/2), decimal(L/2)
    r = (1-(d*t)**2/(1+t*t)).sqrt()
    return tuple(map(Q, (r*y+t*M*z, -t*z, r*z-t*M*y, t*y)))


def seeds(points, long):
    if not long:
        # Rounded angles and slopes found by a numerical search. These
        # merely start Newton iteration and enter no acceptance test.
        with (HERE/'starts.csv').open(newline='', encoding='ascii') as f:
            for row in csv.DictReader(f):
                th = radians(float(row['theta_deg']))
                key = row['k']+row['i']+row['j']
                yield key, start(int(key[0]), D(cos(th)), D(sin(th)), D(row['t']))
        return
    for k in range(3):
        M = decimal(L*(2*k+1)/2)
        for i, j in combinations(range(1, 7), 2):
            # Two endpoints at i, then two crossings at j (geometric proof).
            _, y, z = map(decimal, points[f'A{i}'])
            X, Y, Z = map(decimal, points[f'A{j}'])
            s = (1/(y*y+z*z)-D(1)/4).sqrt()
            for e, f in product((-1, 1), repeat=2):
                u, v = y/2-e*z*s, z/2+e*y*s
                w = u*Z-v*Y + f*(1-(1-u*Y-v*Z)**2).sqrt()
                yield f'{k}{i}{j}', start(k, u, v, w/(X-M))


def labels(key):
    k, i, j = map(int, key)
    return (f'B{k}', f'B{k+1}', f'A{i}', f'A{j}')


@dataclass
class Tangent:
    mid: tuple
    gaps: dict
    contraction: Q


def certify(long=False, saved=None):
    """Return all checked boxes, grouped by the digits k,i,j."""
    points = centers(LONG if long else COMPACT)
    geometry(points, long)
    radius = Q(1, 10**(58 if long else 33))
    counts = ({f'{i}{j}': 4 for i, j in combinations(range(1, 7), 2)}
              if long else COUNTS)
    groups = {f'{k}{ij}': [] for k in range(3) for ij in counts}
    if saved is not None:
        check({k: tuple(map(Q, p)) for k, p in saved['centers'].items()} == points,
              'center mismatch')
        check(Q(saved['radius']) == radius and saved['boxes'].keys() == groups.keys(),
              'box metadata mismatch')
        boxes = ((key, tuple(map(Q, row))) for key in groups for row in saved['boxes'][key])
    else:
        boxes = ((key, candidate([points[n] for n in labels(key)], seed,
                                 digits=92 if long else 60))
                 for key, seed in seeds(points, long))
    with localcontext() as ctx:
        ctx.prec = 125
        for key, mid in boxes:
            check(key in groups and len(mid) == 4, 'invalid box')
            names = labels(key)
            # All checks from here on use exact rational arithmetic.
            rho, _ = verify(points, names, mid, radius)
            gaps = clearance(points, names, [Ball(v, radius) for v in mid])
            for other in groups[key]:
                check(max(map(abs, sub(mid, other.mid))) > 2*radius,
                      f'overlapping boxes for {names}')
            groups[key].append(Tangent(mid, gaps, rho))
    for key, group in groups.items():
        check(len(group) == counts[key[1:]], f'incomplete count for {key}')
    return points, radius, groups


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--dump', type=Path, help='save exact box midpoints and radii')
    mode.add_argument('--check', type=Path, help='verify saved boxes without Newton iteration')
    args = parser.parse_args()
    saved = None
    if args.check:
        saved = json.loads(args.check.read_text(encoding="ascii"))
        check(isinstance(saved, dict) and set(saved) == {"compact", "long"} and
              all(isinstance(part, dict) for part in saved.values()), "invalid certificate")
    data = {}
    for kind in ('compact', 'long'):
        points, radius, groups = certify(kind == 'long', None if saved is None else saved[kind])
        flat = [s for group in groups.values() for s in group]
        print(f'{kind}: {len(groups)} contact sets, {len(flat)} certified free tangents')
        print('  Largest contraction bound (rounded)', format(float(max(
              s.contraction for s in flat)), '.6g'))
        print('  Least lower bound for squared distance minus one (rounded)',
              format(float(min(v for s in flat for v in s.gaps.values())), '.6g'))
        if args.dump:
            data[kind] = dict(centers=points, radius=radius,
                              boxes={k: [s.mid for s in g] for k, g in groups.items()})
    if args.dump:
        args.dump.write_text(json.dumps(data, indent=2, default=str)+'\n', encoding='ascii')


if __name__ == '__main__':
    main()
