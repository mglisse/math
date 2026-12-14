#!/usr/bin/env python3
"""Certify a ten-ball example in which every off-axis pair contributes.

The seeds come from the limiting equations in ORDERED.md. All validation
uses rational intervals in ordinary unscaled point-to-line coordinates.
"""
from argparse import ArgumentParser
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path

from certify import candidate, check, verify, system

B, M, L, R = 3, 6, 4, 20
A = Q(1, R**(M+1))


def example():
    points = {f'B{k}': (Q(k*L),Q(0),Q(0)) for k in range(B+1)}
    for i in range(1, M+1):
        p = 4*i
        points[f'A{i}'] = (Q(R**i), 2-A*A*(p*p+1), 2*A*p)
    for x, y in combinations(points.values(), 2):
        check(sum((u-v)**2 for u,v in zip(x,y)) >= L*L, "insufficient separation")
    transversal = (1-A*L*(B+1), A, Q(0), Q(0))
    check(all(system(x,transversal)[0] < 0 for x in points.values()), "failed transversal")
    return points, transversal


def proposed(points, labels, i, j, e, f):
    with localcontext() as ctx:
        ctx.prec = 200
        a, r = D(1)/R**(M+1), D(1)/R**j
        t = D(4*i + e)
        d = D(4*j) - t
        v = 2*d + f*(2*d*d+2).sqrt()
        seed = (1-a*a*t*t/2, -a*a*r*t*v, a*t, a*r*v)
        return candidate([points[x] for x in labels], tuple(map(Q,seed)), digits=135)


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--dump', type=Path, help='save certified boxes as JSON')
    mode.add_argument('--check', type=Path, help='check existing data without computing seeds')
    args = parser.parse_args()
    points, transversal = example()
    count, maxrho, minexcess = 0, Q(0), Q(1)
    target = 2*B*M*(M-1)
    radius = Q(1, 10**80)
    if args.check:
        saved = json.loads(args.check.read_text())
        centers = {i: tuple(map(Q,t)) for i,t in saved['centers'].items()}
        check(points == centers, "unexpected centers")
        check(transversal == tuple(map(Q,saved['transversal'])), "unexpected transversal")
        check(len(saved["boxes"]) == target, "incorrect number of boxes")
        radius = Q(saved['radius'])
        check(radius > 0, "box radius must be positive")
    data = {"centers":points, "transversal":transversal, "radius":radius, "boxes":[]}
    for k in range(B):
        for i,j in combinations(range(1, M+1), 2):
            labels = (f'B{k}', f'B{k+1}', f'A{i}', f'A{j}')
            boxes = []
            for e, f in product((-1,1), repeat=2):
                if args.check:
                    item = saved['boxes'][count]
                    check(tuple(item['contacts']) == labels, "unexpected contact labels")
                    check(item["signs"] == [e,f], "unexpected sign choices")
                    mid = tuple(map(Q,item["midpoint"]))
                    check(len(mid) == 4, "a line has four chart coordinates")
                else:
                    mid = proposed(points,labels,i,j,e,f)
                check(e*(mid[2]-A*4*i) > radius, "uncertain near sign")
                check(f*(mid[3]*R**j+2*(mid[2]-A*4*j)) > (R**j+2)*radius, "uncertain far sign")
                rho, excess = verify(points, labels, mid, radius)
                for other in boxes:
                    check(max(abs(x-y) for x,y in zip(mid,other)) > 2*radius, "overlapping boxes")
                boxes.append(mid)
                maxrho, minexcess = max(maxrho, rho), min(minexcess,excess)
                if args.dump:
                    data['boxes'].append({'contacts':labels,'signs':[e,f],'midpoint':mid})
                count += 1
    check(count == target, "unexpected count")
    print(f"{len(points)} unit balls, separation >= {L}, scale 1/{R}, one strict transversal")
    print(f"{count} distinct free transverse fourfold tangents certified in disjoint boxes")
    print(f"maximum contraction bound (rounded) {float(maxrho):.6g}")
    print(f"minimum lower bound on squared distance minus one (rounded) {float(minexcess):.6g}")
    if args.dump:
        args.dump.write_text(json.dumps(data,indent=2,default=str)+'\n')


if __name__ == '__main__':
    main()
