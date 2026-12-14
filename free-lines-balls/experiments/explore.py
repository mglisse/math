"""Generate both of the self-contained HTML figures after checking the data."""
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys

from certify import Ball, clearance, example
import ordered

HERE = Path(__file__).resolve().parent


def round_down(value):
    """Three significant digits, represented by an integer and a power of ten."""
    k = len(str(value.numerator)) - len(str(value.denominator))
    if value < Q(10)**k:
        k -= 1
    m = value // (Q(10)**(k-2))
    assert 100 <= m < 1000 and 0 < m * Q(10)**(k-2) <= value
    return [m, k]


def generate(reuse):
    source_name, script, out = (("ordered.json", "ordered.py", "ordered.html") if reuse else
                                ("ten-balls.json", "certify.py", "explore.html"))
    certificate = HERE / source_name
    subprocess.run([sys.executable, HERE / script, "--check", certificate], check=True)
    data = json.loads(certificate.read_text())
    if reuse:
        points, _ = ordered.example()
        s = ordered.A
    else:
        points, s = example(3, 3, 3, 4)
    for row in data["boxes"]:
        mid = list(map(Q, row["midpoint"]))
        box = [Ball(m, Q(data["radius"])) for m in mid]
        bounds = clearance(points, row["contacts"], box)
        row["slack"] = {name: round_down(q) for name, q in bounds.items()}
        row["t"] = float(mid[2]/s)
        if reuse:
            row["v"] = float(mid[3] * points[row["contacts"][3]][0] / s)
            row["offset"] = format(float(mid[0]-1), '.12g')
        else:
            row["v"] = float(mid[3]/(s*s))
        row["coef"] = [format(float(q), '.15g') for q in mid]
    template = (HERE / "explore.template.html").read_text()
    source = template.replace("/*CERTIFICATE*/", json.dumps(data, separators=(",", ":")))
    if reuse:
        source = source.replace("108 free lines", "180 free lines")
    (HERE / out).write_text(source)


if __name__ == "__main__":
    generate(False)
    generate(True)
