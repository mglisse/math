#!/usr/bin/env python3
"""Refresh the numerical data in the offline 3D figure. GPT-6.3-Astra."""
from dataclasses import asdict
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from json import dumps
from math import acos
from pathlib import Path
from re import subn
from camera import Camera, segment
from model import COS, LONG, Q, R, TRANSVERSAL, centers, certify, check, decimal, labels


def lower(v):
    """Round a certified lower bound on distance minus one down to four digits."""
    with localcontext() as ctx:
        ctx.prec = 70
        t = (1+decimal(v)).sqrt()-1
        g = t.quantize(D(1).scaleb(t.adjusted()-3), rounding=ROUND_FLOOR)
    check(g > 0 and (1+Q(g))**2 < 1+v, "invalid displayed gap")
    return str(g.normalize()).lower()


def floats(a):
    return [float(v) for v in a]


def catalogs():
    cam = Camera()
    compact = centers()
    data = {"camera": asdict(cam), "longX": LONG, "T": floats(TRANSVERSAL),
            "step": acos(COS), "radius": float(R),
            "balls": [{"name": k, "center": floats(p)} for k,p in compact.items()]}
    for kind in ("compact", "long"):
        points, _, groups = certify(kind == "long")
        if kind == "compact":
            cam.prepare(points, groups)
        else:
            for name, point in points.items():
                check(point[1:] == compact[name][1:], "moved off cylinder")
            data["finish"] = {key: floats(segment(key, compact)) for key in groups}
        catalog = {}
        for key, group in groups.items():
            lines = []
            for s in group:
                gaps = [None if name in labels(key) else lower(s.gaps[name]) for name in points]
                lines.append({"line": floats(s.mid), "gaps": gaps})
            catalog[key] = lines
        data[kind] = catalog
    return data


def refresh():
    data = catalogs()
    path = Path(__file__).with_suffix(".html")
    source = path.read_text(encoding="utf-8")
    # HTML Preview executes even script elements marked application/json.
    new, n = subn(r'(<template id="geometry">).*?(</template>)',
                  lambda m: m[1]+dumps(data, separators=(",", ":"))+m[2], source)
    if n != 1:
        raise ValueError("Missing or repeated geometry block")
    if new != source:
        path.write_text(new, encoding="utf-8")


if __name__ == "__main__":
    refresh()
