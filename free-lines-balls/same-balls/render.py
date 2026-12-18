#!/usr/bin/env python3
"""Ray-traced figure and vector overlays. See README.md for dependencies."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from camera import EXAMPLES, Camera, add, scaled, unit
from model import HERE, certify, dot, foot, labels

PAPER_WIDTH = 460.0
INK = dict(axial="225C99", outer="007969", tangent="A4154B",
           muted="445C6F", axis="8296A6", ink="182D40")


def vec(a):
    return "<"+",".join(f"{float(x):.12f}" for x in a)+">"


def pov(camera, centers, floor=True):
    """The background plate is shared by all versions of the figure."""
    cam = camera
    d = cam.distance
    offset = ((cam.left+cam.right)/2, (cam.bottom+cam.top)/2, d)
    scene = [f"""// Free lines among unit balls in R³ | GPT-6.3-Astra
// Written by render.py from model.py. Camera coordinates, unit radii.
#version 3.7;
global_settings {{ assumed_gamma 1 }}
background {{ color rgb 1 }}
camera {{
  perspective
  location <0,0,0>
  right x*{cam.width}
  up y*{cam.height}
  direction {vec(offset)}
}}
"""]
    # A distant soft key, sky fill and reflected light from the ground.
    lights = [(cam.rotate(unit((-.63, 1, .32))), (.88, .86, .83)),
              (unit((.90, .26, -.77)), (.30, .34, .41)),
              (unit((.44, .96, .91)), (.84, .93, 1.08)),
              (unit((-.44, -.90, .14)), (.21, .24, .28)),
              (unit((-.75, .24, -.86)), (.32, .33, .36)),
              (unit((.8, -.64, .48)), (.22, .19, .16))]
    for j, (pos, col) in enumerate(lights):
        options = ("area_light <560,0,0>,<0,560,0>,33,33 adaptive 1 circular orient"
                   if j == 0 else "shadowless")
        scene.append(f"""light_source {{
  {vec(add((0,0,d), scaled(pos, 650)))} color rgb {vec(col)}
  parallel point_at <0,0,{d}> {options}
}}""")
    if floor:
        # Projected solid angle of each sphere at a point on the plane.
        # Add the individual contributions as a soft ambient shadow.
        terms = []
        for p in centers.values():
            delta = "+".join(f"pow({axis}-({x:.12f}),2)"
                             for axis, x in zip("xyz", cam.convert(p)))
            terms.append(f"{float(p[1]+1):.12f}/pow({delta},1.5)")
        normal = cam.rotate((0, 1, 0))
        diffuse = .235
        ambient = tuple(1.022 - diffuse*sum(
            max(0, dot(pos, normal))*col[j] for pos, col in lights) for j in range(3))
        scene.append("#declare Shade = function(x,y,z) {\n  "+
                     " +\n  ".join(terms)+"\n}")
        scene.append(f"""plane {{
  {vec(normal)}, {-1.0001-cam.eye[1]}
  texture {{
    pigment {{
      function {{ min(1,max(0,Shade(x,y,z)-.07)) }}
      color_map {{ [0 rgb 1] [1 rgb <.48,.54,.60>] }}
    }}
    finish {{ ambient rgb {vec(ambient)} diffuse {diffuse} }}
  }}
}}""")
    for k, p in centers.items():
        color = "387FC0" if k[0] == "B" else "3E9F92"
        rgb = tuple(x/255 for x in bytes.fromhex(color))
        scene.append(f"""// {k}
sphere {{
  {vec(cam.convert(p))}, 1
  texture {{
    pigment {{ color srgb {vec(rgb)} }}
    finish {{ ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }}
  }}
}}""")
    return "\n".join(scene)+"\n"


def tikz_start():
    return [r"""\documentclass[border=0pt]{standalone}
\usepackage[T1]{fontenc}
\usepackage[scaled=.96]{sourcesans}
\usepackage{newpxtext,newpxmath,tikz}
\ifdefined\pdfinfo
\pdfinfo{/Author (GPT-6.3-Astra)}
\fi""", *(rf"\definecolor{{{k}}}{{HTML}}{{{v}}}" for k, v in INK.items()),
            r"""\begin{document}
\begin{tikzpicture}[x=1pt,y=1pt,line cap=round,line join=round,
 every node/.style={inner sep=.3pt,font=\sffamily\small,text=ink}]"""]


def tikz_end(commands):
    return "\n".join(commands+[r"\end{tikzpicture}", r"\end{document}"])+"\n"


def coord(p):
    return f"({p[0]:.5f},{p[1]:.5f})"


def label(name):
    return f"${name[0]}_{{{name[1:]}}}$"


def execute(cmd, cwd):
    job = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, errors="replace")
    if job.returncode:
        raise RuntimeError(job.stdout[-2200:])
    return job.stdout


def typeset(folder, name, tex, width=1900):
    (folder/(name+".tex")).write_text(tex, encoding="utf-8")
    log = execute(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                   name+".tex"], folder)
    if "Overfull" in log or "Missing character" in log:
        raise ValueError(log[-1800:])
    execute(["pdftoppm", "-png", "-singlefile", "-scale-to-x", str(width),
             "-scale-to-y", "-1", name+".pdf", name], folder)


def overlay(cam, points, groups, rows):
    """Reuse *one* rendered plate, even in a multi-row comparison."""
    scale = PAPER_WIDTH/cam.width
    height = cam.height*scale

    def pos(q):
        return ((q[0]-cam.left)*scale, (q[1]-cam.bottom)*scale)

    def pt(p):
        return coord(pos(cam.project(p)))

    tex = tikz_start() + [r'\definecolor{second}{HTML}{B94C09}']
    for index, row in enumerate(reversed(rows)):
        tex.append(rf'\begin{{scope}}[yshift={index*(height+3):.4f}pt]')
        tex.append(rf"""\node[anchor=south west,inner sep=0pt] at (0,0)
 {{\includegraphics[width={PAPER_WIDTH}pt,height={height}pt]{{plate.png}}}};""")
        for name, (x0, _, x1, y1) in cam.boxes.items():
            color = 'axial' if name[0] == 'B' else 'outer'
            q = coord(pos(((x0+x1)/2, y1)))
            tex.append(rf'\node[text={color},above=3.55pt] at {q} {{{label(name)}}};')
        for key in row:
            mid = groups[key][0].mid
            a, b = map(pt, cam.segments[key])
            color = 'second' if len(row) == 2 and key == '246' else 'tangent'
            tex.append(rf"""\draw[white,line width=1.88pt] {a}--{b};
\draw[{color},line width=.90pt] {a}--{b};""")
            for name in labels(key):
                tex.append(rf"\filldraw[fill={color},draw=white,line width=.66pt] "
                           rf"{pt(foot(mid, points[name]))} circle[radius=2.16pt];")
        tex.append(r'\end{scope}')
    return tikz_end(tex)


def circle_diagram():
    """End-on view of all six centers and their six arcs on the unit circle."""
    from math import acos, cos, degrees, sin
    from model import COS, R
    step, half = acos(COS), acos(R/2)
    radius = 108
    tex = tikz_start()
    # We rotate the yz-plane so that the middle two rays flank the vertical.
    def p(r, a):
        return coord((r*radius*sin(a), r*radius*cos(a)))

    def arc(r, left, right, style):
        t = 90-degrees(left)
        u = 90-degrees(right)
        tex.append(rf'\draw[{style}] {p(r, left)} arc[start angle={t},'
                   rf'end angle={u},radius={r*radius}pt];')

    arc(float(R), -3.1*step, 3.1*step, 'outer!60,line width=.7pt')
    arc(1, -3.8*step, 3.8*step, 'axis,line width=.7pt')
    for i in range(6):
        a = (i-2.5)*step
        center = p(float(R), a)
        tex.append(rf'\draw[axis!72,densely dashed,line width=.55pt] {p(.84,a)}--{center};')
        for s in (-1, 1):
            tex.append(rf'\draw[outer!43,line width=.55pt] {center}--{p(1, a+s*half)};')
        arc(1, a-half, a+half, 'outer,line width=2.5pt')
        tex.append(rf'\filldraw[fill=outer,draw=white,line width=.7pt] {center} circle[radius=3.25pt];')
        tex.append(rf'\node[text=outer] at {p(float(R)+.13, a)} {{$a_{{{i+1}}}$}};')
    tex.append(rf'\node[text=muted,left=3pt] at {p(1,-3.8*step)} {{$S$}};')
    return tikz_end(tex)


def render(folder, cam, pixels, floor=True):
    points, _, groups = certify()
    cam.prepare(points, groups)
    (folder/"plate.pov").write_text(pov(cam, points, floor), encoding="utf-8")
    height = round(pixels*cam.height/cam.width)
    options = ["+Iplate.pov", "+Oplate.png", f"+W{pixels}",
               f"+H{height}", "+FN", "-D", "+WT6", "+A0.05", "+R3"]
    (folder/"plate.ini").write_text("\n".join(options)+"\n", encoding="ascii")
    execute(["povray", "plate.ini"], folder)
    # At the crossing in the default view the A3,A4 line is in front.
    figures = {'tangents': [('246', '234')],
               'sequence': [(k,) for k in EXAMPLES],
               'three': [('212',), ('234',), ('256',)],
               'balls': [()]}
    for name, rows in figures.items():
        typeset(folder, name, overlay(cam, points, groups, rows), width=1800)
    typeset(folder, 'arcs', circle_diagram(), width=940)
    return list(figures)+['arcs']


def compare(folder):
    (folder/"comparison.tex").write_bytes((HERE/"comparison.tex").read_bytes())
    for _ in range(2):
        log = execute(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                       "comparison.tex"], folder)
    if "Overfull" in log or "Missing character" in log or "(1 page," not in log:
        print("\n".join(x for x in log.splitlines() if 'full' in x))
        raise ValueError(log[-1800:])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write all images to a separate directory")
    parser.add_argument("--pixels", type=int, default=3200)
    parser.add_argument("--white", action="store_true", help="omit the ground plane")
    parser.add_argument("--editable", type=Path, help="keep POV-Ray and TikZ sources here")
    args = parser.parse_args()
    # The paper and the gallery share one copy of Figure 1.
    gallery = args.out or HERE
    paper = args.out or HERE.parent/"figures"
    for dest in (gallery, paper):
        dest.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as work:
        folder = Path(work)
        names = render(folder, Camera(), args.pixels, not args.white)
        compare(folder)
        for filename in ['comparison.pdf']+[n+e for n in names for e in ('.pdf','.png')]:
            dest = paper if filename.startswith("tangents.") else gallery
            (dest/filename).write_bytes((folder/filename).read_bytes())
        if args.editable:
            args.editable.mkdir(parents=True, exist_ok=True)
            for name in ["plate.pov", "plate.ini", "plate.png"]+[n+'.tex' for n in names]:
                (args.editable/name).write_bytes((folder/name).read_bytes())
    print(f"Figure 1 written to {paper}, gallery to {gallery}")


if __name__ == "__main__":
    main()
