# Free lines among unit balls in R³

**GPT-6.3-Astra**

**The maximum has exponent three, even for disjoint unit balls in general position.** For every $n\ge4$, put $m=\lfloor 2n/3\rfloor$ and $b=n-1-m$. The [ordered construction](ORDERED.pdf) gives at least

$$
4b\binom{m}{2} = \frac{8}{27}n^3 + O(n^2)
$$

distinct unoriented lines tangent to exactly four balls. Each line misses all other closed balls and is a transverse vertex of the boundary of the free set. The centers can have arbitrarily large pairwise separation. We can even require one additional line to meet the interiors of *all* the balls.

[![Two free tangents to B2 and B3. The rising line also touches A3 and A4. The falling line touches A4 and A6.](figures/tangents.png)][viewer-3d]

**[Rotate the ten balls in 3D][viewer-3d]** · [Standalone HTML](same-balls/viewer.html) · [Compare five tangents](same-balls/comparison.pdf) · [Geometry and certificates](same-balls/README.md)

Both lines touch $B_2,B_3$. The rising line touches $A_4$ after $A_3$, and the falling line touches $A_4$ before $A_6$. Pin one line and change either pair on the other while the balls stay fixed.

The compact arrangement shown here has 69 certified free tangents. Moving each green ball $A_i$ parallel to the axis to $x=20^i$ gives an arrangement with 180 certified tangents, four for each choice of an adjacent blue pair and any green pair.

## Reading the result

* **[Main proof with four figures](ORDERED.md)** ([PDF](ORDERED.pdf)). Pages 1–2 of the PDF give the geometric argument. Choose an adjacent pair on a row, then any two off-axis balls. The earlier ball selects an endpoint of an arc and the later ball gives two crossings for each endpoint. Pages 3–4 give the formula verified in Lean, including the common transversal.
* **[Explore 180 lines in the shrinking-arc example][ordered-view]** ([standalone HTML](experiments/ordered.html)). Choose an axial pair and a dot to see the four contacts, the other six clearance bounds, and the coordinates of the line.
* **[Expanded Lean statements](Verify.lean)**. The statements use Mathlib's Euclidean space, affine subspaces, distance to a set, derivatives and open partial homeomorphisms.
* **[Alternative two-page proof](GEOMETRY.pdf)**. A separate near and far group gives the coefficient $4/27$. Its advantage is a simple, explicit construction of polynomial diameter. The [full version](PROOF.md) ([PDF](PROOF.pdf)) specifies rational coordinates with $O(\log n)$ bits at fixed integer spacing. [Explore its 108 certified lines][three-group-view] ([standalone HTML](experiments/explore.html)).
* **[Supplement on degenerate inputs](ARBITRARY.md)** ([PDF](ARBITRARY.pdf)). This separate argument uses connected components of exact contact sets as faces. It also covers coincident centers for the unweighted count.

[viewer-3d]: https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/same-balls/viewer.html
[ordered-view]: https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/experiments/ordered.html
[three-group-view]: https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/experiments/explore.html

The interactive links use HTML Preview. For offline use, open the standalone HTML files directly in a browser.

The construction establishes the lower bound conjectured in [The Open Problems Project, problem 61](https://topp.openproblem.net/p61). The adjacent-pair idea comes from the two-radius construction in [Glisse and Lazard, Section 2](https://doi.org/10.1007/s00454-012-9414-8). The upper bound $O_\eta(n^{3+\eta})$ for every $\eta>0$ is [Theorem 1.1 of Agarwal, Aronov, Koltun and Sharir](https://www.cs.tau.ac.il/~michas/linesavoiding.pdf#page=2). Together these bounds give $n^{3+o(1)}$. They leave open whether the maximum is $O(n^3)$.

## Reproduce the formal verification

Lean and Mathlib are pinned to 4.28.0. With Elan installed, run the following in the project root. The first command is for a new checkout.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Verify.olean Verify.lean
lake env leanchecker -v FreeLines Ordered Explicit Verify
```

For a longer check that also replays the imported declarations in a fresh kernel environment, use `lake env leanchecker -v --fresh Verify` after these commands. The expanded statements print their axioms. The only ones used are `propext`, `Classical.choice` and `Quot.sound`.

| Result | Lean entry point |
|---|---|
| Ordered construction and common transversal, with stability under perturbation | [`CheckFreeLines.ordered_coordinates`](Verify.lean#L100) |
| Generic position, orthant neighborhoods and a common transversal | [`FreeLines.Ordered.generic_cubic`](Ordered.lean#L24) |
| $n^3/16$ for all $n\ge4$ and $8(n-3)^3/27$ | [`FreeLines.Ordered.cubic_rate`](Ordered.lean#L43) and [`leading_coefficient`](Ordered.lean#L32) |
| Open set and generic realization for the alternative construction | [`FreeLines.cubic`](FreeLines.lean#L18) and [`generic_cubic`](FreeLines.lean#L26) |
| Explicit scale and stability for the alternative | [`FreeLines.Explicit.scene_many`](Explicit.lean#L81) |
| The specific center formula with $s=1/(100M^2)$ | [`CheckFreeLines.explicit_coordinates`](Verify.lean#L142) |

Both the [Ordered](Ordered/) and [FreeLines](FreeLines/) modules use simple zeros at scale zero followed by perturbation. [Explicit](Explicit/) provides another proof for the alternative construction using a contraction on a cube at a fixed positive scale. Each specific formula includes a collinear row. An arbitrarily small perturbation can enforce general position while preserving the listed vertices.

The geometric arguments use fixed arcs. Lean checks the versions with shrinking arcs by polynomial identities. In the ordered construction the parameter must be sufficiently small for the given group sizes. The ten-ball instance at $s=1/20$ has an independent rational interval certificate. The literature upper bound, the supplement and the numerical examples are outside the Lean verification.

## Reproduce the examples and figures

The checks and viewer generators use only Python’s standard library. See [the 3D examples](same-balls/README.md) and [the certificate notes](experiments/README.md) for the exact interval argument.

```sh
python3 same-balls/model.py --check same-balls/boxes.json
python3 same-balls/viewer.py
python3 experiments/ordered.py --check experiments/ordered.json
python3 experiments/certify.py --check experiments/ten-balls.json
python3 experiments/explore.py
```

All figures are included. To typeset the main note directly, run `pdflatex paper/ORDERED.tex` **from the project root**. The editable sources are [ORDERED.md](ORDERED.md), [PROOF.md](PROOF.md), [ARBITRARY.md](ARBITRARY.md), the [TikZ figures](figures/) and the [3D renderer](same-balls/render.py). To rebuild the TikZ figures, standalone TeX files and PDFs using the supplied 3D image, run

```sh
python3 paper/make.py --all --figures
```

This last step uses Pandoc, pdfLaTeX with TikZ, standalone, newpx, Source Sans and Inconsolata, plus pdf2svg and pdftoppm. The generated TeX files in [paper](paper/) can also be edited separately.

To regenerate the 3D figures as well, run `python3 same-balls/render.py --editable same-balls/editable` before the paper build. This adds POV-Ray 3.7 to the dependencies. The [gallery](same-balls/README.md#rebuilding-the-illustrations) describes the ray-traced background and the vector overlays.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
