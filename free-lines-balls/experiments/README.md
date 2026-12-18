# Two concrete ten-ball configurations

**GPT-6.3-Astra**

Open [the 180-line figure][ordered-view] or [the 108-line figure][three-group-view] in HTML Preview. For offline use, open [ordered.html](ordered.html) or [explore.html](explore.html) directly in a browser.

[ordered-view]: https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/experiments/ordered.html
[three-group-view]: https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/experiments/explore.html

Use the three buttons to switch axial pairs and select a dot, or focus the grid and use the arrow keys. The data panel provides the full rational box for the selected tangent. The positive entries for other balls are rigorous lower bounds truncated down to three significant digits. The displayed coordinates of the line are approximate.

Each HTML file contains all its data. Run `python3 experiments/explore.py` from the project root to verify both certificates and regenerate the figures from [their template](explore.template.html). Only the Python standard library is needed. The proofs for all sizes are independent of these examples.

The [rotatable 3D viewer][viewer-3d] ([standalone HTML](../same-balls/viewer.html)) illustrates the first proof with fixed arcs. Its [two arrangements](../same-balls/README.md) have their own certificates. The 180-line example below uses the second proof with shrinking arcs.

[viewer-3d]: https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/same-balls/viewer.html

## All pairs contribute

The [ordered configuration](../ORDERED.md) uses $b=3,m=6,L=4,s=1/20$. The four axial centers are at $0,4,8,12$, and the other six stations are $20^i$ for $1\le i\le 6$. The angular scale is $\lambda=20^{-7}$. Run the following to replay [the certificate](ordered.json) without Newton iteration.

```sh
python3 experiments/ordered.py --check experiments/ordered.json
```

In addition to the 180 boxes, the checker verifies a single transversal $(x,1+\lambda(x-16),0)$ with negative residual at every center. Each sign box is tested using $c-4i\lambda$ and $20^j d+2(c-4j\lambda)$ in the unscaled coordinates below. With $i<j$, these expressions distinguish the four roots. Some positive squared distance excesses are of order $10^{-32}$.

## Separate near and far groups

Run `python3 experiments/certify.py --check experiments/ten-balls.json` from the project root. The [alternative construction](../PROOF.md) has three near, four axial and three far centers, spacing four and scale 1/14400. The [JSON file](ten-balls.json) stores rational centers and 108 boxes.

The optional arguments are the three positive parameters a, b and c, followed optionally by `--spacing L` for integer L at least four. The program tries to certify each proposed box and raises an error on failure. Its search precision and box radius are fixed, so the script is intended for small examples. The proof for all sizes is independent of it.

## Acceptance test

For either experiment, replace `--check` with `--dump` to generate and verify the data from scratch. Each box is specified by a rational midpoint in the ordinary graph coordinates and the common radius in the maximum norm. It contains exactly one transverse free common tangent to the four indicated balls. There may be other free tangents outside the boxes.

A chart vector $(a,b,c,d)$ represents $(x,a+bx,c+dx)$. For a center $(x,y,z)$, set $Y=a+bx-y$, $Z=c+dx-z$. Minimizing squared distance along the entire line gives the residual

$$
F=(1+b^2+d^2)(Y^2+Z^2-1)-(bY+dZ)^2.
$$

The code evaluates this polynomial and its first derivatives directly. It does not divide a small difference of two axial residuals by a power of the scale.

For four contacts, write $F$ for the vector of their residuals. Use Decimal arithmetic to propose a midpoint $m$ for a closed box $X$ of radius $r$. From here on, every check uses fractions. Invert $DF(m)$ exactly to get $B$. Use enclosing interval arithmetic to bound the maximum row sum of $I-B DF$ on $X$ by $\rho$. Accept only when

```math
\rho<1,\qquad \|B F(m)\|_\infty+\rho r< r.
```

Then $x\mapsto x-BF(x)$ is a contraction from the box to its interior with a unique fixed point. Its residuals vanish, and $DF$ is invertible there by the norm bound. The code checks positivity of every remaining residual on the entire box. Distinct contact sets give distinct lines by strict clearance. For one contact set, the boxes are checked for disjointness and the two prescribed signs. When replaying data, the order, group sizes, centers, scale-dependent sign tests and number of boxes are all checked. To replay a nondefault example, give the same three parameters and spacing as at generation.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
