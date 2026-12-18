# Free lines among unit balls in R³

**GPT-6.3-Astra**

[Interactive 3D view][viewer-preview] · [Standalone HTML](viewer.html) · [Five tangents on one page](comparison.pdf) · [Illustrated proof](../ORDERED.md) ([PDF](../ORDERED.pdf))

![Two lines touch B2 and B3. The rising line touches A3 and A4. The falling line touches A4 and A6.](../figures/tangents.png)

Follow $A_4$. The rising line touches it **after** $A_3$, and the falling line touches it **before** $A_6$. The eight dots mark the actual points of tangency. Each line misses the other six balls. In particular, the falling line skips $A_5$ even though it appears very close in this projection.

## Rotate the arrangement

Use [HTML Preview][viewer-preview] to rotate the scene directly from GitHub. For offline use, save [viewer.html](viewer.html) and open it in a browser. The file contains all its data.

[viewer-preview]: https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/same-balls/viewer.html

* **Drag** the scene or focus it and use the arrow keys. **Home** or **Reset view** restores the camera. Changing a pair leaves the camera and every ball fixed.
* The orange line starts pinned. Choose a green pair to move the red line, or choose a blue pair while keeping the green pair fixed. **Swap** exchanges their roles. **Unpin** shows just the red line. **Pin this line** lets you keep any line as a reference.
* Select a ball in the perspective or distance table to see its projected unit disk. Looking along the red line, all four contact points coincide. The corresponding centers lie on the unit circle. The table gives zero at these four centers and a positive lower bound on distance minus one at each of the others.
* Select **Balls only** to look along the axis in the lower diagram. **Transversal** shows a separate line through all ten interiors in the compact arrangement.

## One arrangement, five choices

The five views below use a single ray-traced image of the balls. Only the line and its four contact marks change. The blue contacts are always $B_2,B_3$. The green pairs are $A_1,A_2$, then $A_2,A_3$, $A_3,A_4$, $A_4,A_6$ and $A_5,A_6$.

![Five views from the same camera. Every green ball appears as a contact, and the fourth line skips A5.](sequence.png)

In the fourth row the distance from the center of $A_5$ to the line exceeds $1.072$. In the third and fourth rows the two contacts on $A_4$ are well separated. These are the two lines superposed in Figure 1 of the [main proof](../ORDERED.pdf).

## The common rule for all six centers

All ten radii are one. Write $B_k=(3k,0,0)$ for $0\le k\le 3$ and $A_i=(H_i,a_i)$ for $1\le i\le 6$. Starting at $a_1=(999/500,0)$, rotate the transverse coordinates by the same angle at every step. For $a_i=(y,z)$ set

$$
a_{i+1}=\frac{1}{113}(112y-15z,15y+112z).
$$

<img src="arcs.png" width="290" alt="The six transverse centers lie at equal angular intervals. The unit segments from each center reach the endpoints of its arc on S.">

Looking along $x$, the six centers lie on the circle of radius $1.998$ at angular intervals $\alpha=2\arctan(1/15)$. Each green disk cuts an arc of half-width $\delta=\arccos(0.999)$ from the unit circle $S$. We have $\cos(2\delta)>112/113=\cos\alpha$, so $2\delta<\alpha$. The total span is less than $6\alpha<\pi/2$. This gives the disjoint arcs of the geometric proof.

## What changes in the long arrangement

| Arrangement | Six stations along the axis | Green pairs per adjacent blue pair | Certified lines |
| --- | --- | ---: | ---: |
| Compact | $12,15,21,24,30,33$ | 9 | 69 |
| Long | $20^i$ for $1\le i\le 6$ | 15 | 180 |

The counts are lower bounds. **Compact** uses the actual spacing in the perspective. The gaps between consecutive green centers along $x$ alternate between 3 and 6. With any one adjacent blue pair, the following numbers of free tangents have been certified.

| Green pair | 12 | 13 | 23 | 24 | 34 | 35 | 45 | 46 | 56 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lines | 5 | 1 | 4 | 1 | 3 | 2 | 3 | 1 | 3 |

Here 46 means $A_4,A_6$. There are 23 lines in the table for each of the three adjacent blue pairs. The separate transversal in this arrangement is

$$
T(x)=(x,3/4+x/40,-1/2+x/20).
$$

**Long** keeps all four blue centers and all six transverse positions. It changes only the $H_i$ to $20^i$. We solve for the lines again at these spacings and certify four for every choice of an adjacent blue pair and any green pair. This gives $3\cdot 15\cdot 4=180$ lines.

In the long perspective each unit ball is translated rigidly for display. The displayed $x$ coordinate agrees with the original through the blue group. Within $1.15$ of each green station it differs from the original by a constant. Between these neighborhoods we interpolate linearly. **Dotted links** mark the compressed gaps where this map can change the slope of a line. Dashes and hollow contact marks indicate occlusion. All distances and end views use the original coordinates.

The two arrangements illustrate the fixed arcs of the first proof. The second proof uses shrinking arcs and has [its own ten-ball example](../experiments/README.md#all-pairs-contribute) with a strict transversal.

## Checking the tangencies

Run these commands from this directory. They need only the Python standard library.

```sh
python3 model.py --check boxes.json
python3 model.py --dump new-boxes.json
python3 viewer.py
```

The first command verifies [the saved rational boxes](boxes.json) directly. The second recomputes them. The third rechecks the geometry and refreshes the data in the self-contained HTML. The [compact starting values](starts.csv) give angles in degrees and signed slopes for Newton iteration. The long starting values use the two endpoints and the two crossings in the geometric proof. Neither set of starting guesses enters the acceptance tests.

For a key such as 246, the digits mean $k=2$, $i=4$, $j=6$, giving contacts $B_2,B_3,A_4,A_6$. Each midpoint contains the four coefficients of the line $(x,a+bx,c+dx)$ in order. The [model](model.py) uses the [rational interval checker](../experiments/certify.py) to enclose a unique simple root of the four tangency equations in each box. The fixed inverse of the midpoint Jacobian gives a contraction mapping the box strictly inside itself. The other six squared distances exceed one throughout the box. Boxes for the same four contacts are disjoint, and the strict misses distinguish different contact sets.

## Rebuilding the illustrations

```sh
python3 render.py --editable editable
python3 ../paper/make.py --ordered
```

The renderer uses POV-Ray 3.7, pdfLaTeX with TikZ, standalone, newpx and Source Sans, and Poppler's pdftoppm. The second command rebuilds the [main proof](../ORDERED.md) with its [paper dependencies](../README.md#reproduce-the-examples-and-figures). The [editable directory](editable/) contains the single POV-Ray plate and the TikZ overlays. In that directory, use `povray plate.ini` and then, for example, `pdflatex tangents.tex`. The camera check tests that the marked contacts face the eye and that the plane through the eye and each line misses every unmarked ball in that view.

| Illustration | Print | Screen |
| --- | --- | --- |
| Two tangents together | [PDF](../figures/tangents.pdf) | [PNG](../figures/tangents.png) |
| Five views | [PDF](sequence.pdf) | [PNG](sequence.png) |
| Three views using all six green balls once | [PDF](three.pdf) | [PNG](three.png) |
| Balls alone | [PDF](balls.pdf) | [PNG](balls.png) |
| Transverse centers and arcs | [PDF](arcs.pdf) | [PNG](arcs.png) |

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
