# Transfer to arbitrary lines without a logarithmic loss

**GPT-6.3-Astra**

**Theorem.** Suppose that for each $1\le r\le n$, the diagram of any $r$ generic lines has at most $D r^2$ connected features, where $D\ge1$. Then any $n$ lines have at most $C D n^2$ connected features for an absolute $C$. In particular an exact quadratic bound in general position would suffice for the same bound on arbitrary inputs.

This note refines [Section 12](EXPONENT.md#12-arbitrary-lines-and-multiple-ties) for the number of features alone. The bound there still applies to the stronger count including memberships and incidences. Here generic means pairwise skew, with affinely independent nearest projections at every center. See the [Mathlib formulation](Voronoi/General.lean), its [geometric justification](Voronoi/ContactPoints.lean) and [the transfer theorem](Voronoi/Levels.lean).

## 1. Why count minima?

At a point where $m$ lines tie, sampling can produce a generic vertex with probability of order $1/m$. This is sufficient to pay for the point. The loss of a logarithm in Section 12 comes from paying for **every** feature approaching it, potentially $m$ of them. For instance, many lines may tie along an arc and just one more may touch the tie at an isolated point. Most of the pair features may pass straight by.

We choose a height and charge a feature only where it attains its minimum in the closure. A pair feature that starts at a multiple tie has a small section just above that tie. Along the section it has two ends. If both ends still carried almost all the original labels, three of those labels would agree at two points of the same height near the original tie. The height is chosen to preclude this. At the end with fewer labels, there are many choices of a fourth line to uncover by sampling. That is where the factor missing in Section 12 is recovered.

We use the following results from Section 12. We merge duplicates. A feature is a connected component of $`R_S=\{x:T(x)=S\}`$, where $T(x)$ is the set of all nearest lines. The foot $`q_i(x)`$ is the orthogonal projection of $x$ on line $i$. Use scores $`F_i`$ as in (2), so larger scores win and $`\nabla F_i=q_i`$.

* There are $O(n^2)$ strict one-label features. At any point with $m$ winners only $O(m)$ features have it in their closure, by Sections 12.3–12.4.
* List the zero-radius ties, all mixed points, and the noncontinuing points with at least $\max(3,m/2)$ singleton labels. Here a singleton has its own foot among the winners, and a mixed point has both a repeated foot and another foot. By (53), summed over the first two classes, the number of pairs of winners sharing a foot is $O(n^2)$. Indeed each pair contributes at most three times.
* In the last class the number of points with $`b\le m<2b`$ is $O(D n^2/b)$ by Section 12.2. Summing this **unweighted** estimate over powers of two shows that the list has $O(D n^2)$ points.
* At an unlisted tie of at least three labels with more than one foot, all feet are distinct and the tie continues. Locally all winners agree on the entire smooth equality curve of any three of them.

## 2. Height and the ordinary minima

We need a height that separates points on a triple curve and also works where two feet coincide. A squared distance does this and ensures a minimum exists even for unbounded features. Let $`H(y)=|y-o|^2`$. At each listed positive-radius point $x$ impose the following conditions on $o$.

1. For each pair $i,j$ of winners with different feet, $H$ and $`F_i-F_j`$ have independent differentials at $x$. For any three winners with three different feet, $H$ and their two differences form local coordinates.
2. Suppose $i,j$ have the same foot $p$. Their bisector is the union of the planes
   ```math
        (u_i\pm u_j)\cdot(y-x)=0
   ```
   by the quadratic expansion at $x$. On each plane, $H$ and $`F_i-F_k`$ form local coordinates for every winner $k$ with foot different from $p$.

These are finitely many avoidances of proper affine subspaces. In the first condition any three different feet are noncollinear on the winning sphere. In the second, both planes contain the direction $p-x$ and
```math
           (p-q_k(x))\cdot(p-x)=|p-q_k(x)|^2/2>0.
```
Thus the restricted comparison has nonzero differential before the choice of height.

On the closure of each feature $C$ of at least two labels take the minimum $x$ of $H$, breaking ties lexicographically by the three coordinates. This exists by compactness of sublevel sets. Write $S$ for the labels of $C$ and $T=T(x)$, so $S\subseteq T$.

**Common foot.** If the labels of $S$ all have the same foot $p$ at $x$, then $p$ also belongs to the closure of $C$. Every input line through $p$ is a winner at $x$ with foot $p$, since a closer projection would beat $S$. Translate points of $C$ close to $x$ by $p-x$. Among the lines through $p$ this preserves all comparisons, since the displacement is orthogonal to them. All other lines lose close to $p$. The segment to each translated point stays in $C$ by concavity of the score differences against outsiders along this displacement. Taking limits proves the claim. All such features cost $O(n^2)$ by the local bound and the zero-radius count.

**A bounded number of minima.** On the unrestricted equality locus of a fixed pair or triple there are $O(1)$ strict local minima for the lexicographic order of $`(H,y_1,y_2,y_3)`$. The predicate has bounded real-algebraic format, using one neighborhood radius and comparison with all points in it. The bounded-format theorem of Appendix B gives a uniform bound on the number of connected components. Each is a point. On a continuous path of these minima, the first coordinate of the tuple is locally minimal everywhere, hence constant. Apply the same argument to each successive coordinate. Here one may use semialgebraic path connectedness of each component.

**Unlisted minimum.** If $T$ has size two, $C$ contains a relatively open neighborhood of $x$ in its bisector. Its minimum is one of the bounded list for this pair. If $`m=|T|\ge3`$, then $x$ lies on a continuing tie with distinct feet. Its local common curve lies in the closure of $C$. For $S=T$ this follows by relative openness. For $S\ne T$, three labels in $S$ would force all of $T$ nearby, so $S$ is a pair and the assertion follows from Section 12.4. Consequently $x$ is a strict local minimum on the equality locus of **every** triple of $T$.

For $`b\le m<2b`$, use the three-label test of Section 12.1. With probability bounded below by an absolute positive constant exactly three labels of $T$ survive. They win strictly over all other retained lines at $x$, and all such triples persist in one simultaneous generic perturbation by independent gradients. If $r$ lines survive, there are at most $D r^2$ distinct successful triples. Each accounts for $O(1)$ original minima, each of which accounts for $O(b)$ features. Since $\mathbb E r^2=O((n/b)^2)$, this costs $O(D n^2/b)$ features. Summation gives $O(D n^2)$.

**Lean.** [Height order](Voronoi/Levels/Order.lean) · [Choice of height](Voronoi/Levels/Choice.lean) · [Charts](Voronoi/Levels/Charts.lean) · [Common foot](Voronoi/Levels/Shared.lean) · [Isolated minima](Voronoi/Levels/Constant.lean) · [Uniform bound](Voronoi/Levels/Low.lean) · [Ordinary minima](Voronoi/Levels/Ordinary.lean) · [Sampling](Voronoi/Levels/OrdinaryCount.lean)

## 3. Two ends just above a listed minimum

A listed minimum with $`m<12`$ costs $O(1)$. One with fewer than $m/2$ singleton labels costs $O(m)$, paid by its repeated pairs. We may thus fix a listed positive-radius $x$ with $m\ge12$ and at least $m/2$ singletons. Only one feature can contain $x$, so assume $S\subsetneq T$. We have already handled the case of one foot for $S$ at $x$.

Choose disjoint neighborhoods of the listed points and work in a small closed ball about $x$ inside its neighborhood. Only labels of $T$ can win there. We may shrink the ball for all the coordinate charts of Section 2 at once. In particular the following facts hold on each level $H=H(x)+\eta$ in the ball.

* A fixed triple with three different feet at $x$ can tie at most once.
* For a pair $i,j$ with the same foot at $x$, there are at most four points where both win together with any label having a different foot at $x$. To see this, work on one of the two planes in Section 2. Use $H$ and one transverse coordinate in a rectangular chart. At a fixed height every relevant comparison $`F_i-F_k`$ is strictly monotone in that coordinate, since its derivative has constant nonzero sign on a small rectangle. The intersection of their weak winning intervals is an interval. An equality can occur only at an end. The small ball is taken inside the rectangle, and two planes give at most four ends altogether.

The minimum of $H$ on $\overline C$ is locally strict at $x$, even before breaking ties. For any third winner added to two labels of $S$ with distinct feet at $x$, the three equalities of scores and height isolate $x$ at height $H(x)$. This follows from the first chart when all three feet differ and from the two plane charts otherwise. A nearby point of $\overline C$ with only the pair winning is in $C$ and is relatively interior on the bisector. There $H$ can decrease by the first condition of Section 2, which excludes another minimum.

Choose one sufficiently small $`\eta>0`$ for all these features at $x$. Each meets the level in the open ball, and its closure misses that level on the boundary of the ball. Indeed strictness and compactness give a positive height gap on the boundary wherever the closure meets it. Take $\eta$ also below the height excess at one point of each $C$ in the ball. If $C$ missed the level inside, its intersection with the open ball below the level would be both open and closed in $C$, contradicting connectedness. There are finitely many features.

Call a point $y$ on the level **large** if $`s=|T(y)|>7m/8`$. At most one point is large. Two such points have more than $3m/4$ common labels and therefore at least three common singletons of $T$. The first chart precludes this.

If $`|S|\ge3`$, take a point of $C$ on this level. At most one such feature uses a large point. If $`S=\{i,j\}`$, complete $`H,F_i-F_j`$ to smooth local coordinates with a linear coordinate $l$. Take the minimum and maximum of $l$ on the compact section of $\overline C$ in the ball at this level. These extrema differ because $C$ contains a relatively open piece of the level on the bisector. Each extremum has at least three winners, since an exact pair would be interior and $l$ could vary both ways. At least one extremum is not large.

Thus, up to $O(1)$ features per listed point, each feature has in its closure a level point $y$ with
```math
        3\le s\le 7m/8,\qquad
        U=T(y)\subseteq T,\qquad
        \text{at least two feet among the labels of }U\text{ at }x.
```
By the local bound at $y$ it suffices to pay $O(s)$ for each selected point. We use only a finite selection.

**Lean.** [Plane intervals](Voronoi/Levels/Active.lean) · [Strict minimum](Voronoi/Levels/Start.lean) · [Compact sections](Voronoi/Levels/Sections.lean) · [Extrema](Voronoi/Levels/Extremes.lean) · [Uniqueness of a large tie](Voronoi/Levels/Large.lean) · [Smaller end](Voronoi/Levels/Ends.lean) · [Common level](Voronoi/Levels/Collect.lean)

## 4. Paying for the smaller ties

Count singleton labels **inside $U$ using their feet at $x$**. If there are fewer than $\max(3,3s/4)$, at least $s/4$ labels are in repeated groups. The plane argument bounds the number of selected points per repeated pair at $x$ by four. Each group of size $j\ge2$ supplies at least $j/2$ pairs. The sum of $s$ over this case is $O(n^2)$.

Otherwise select a fixed set $V\subseteq T\setminus U$ of $\lceil s/7\rceil$ labels, possible since $s\le7m/8$. These labels win at $x$ and lose at $y$. Put $F=U\cup V$. We have at least $`\max(3,|F|/2)`$ available singleton labels in $U$. Bin by $`b\le |F|<2b`$ and sample by Section 12.1. For **each** $j\in V$ ask for exactly a triple of the available labels in color zero and $j$ in a prescribed retained nonzero color to survive in $F$. That color translates $j$ to raise its score at $x$, as in Section 12.2. The probability for each $j$ is $\Omega(1/b)$. These events are disjoint, and $`|V|=\Omega(b)`$, so the probability is bounded below by an absolute positive constant. Other labels of $T$ outside $F$ have no sampling conditions.

**A successful point gives a vertex.** Follow the winning triple's local equality curve between $y$ and $x$, within the chosen neighborhood. The ball can be taken sufficiently small for this for every candidate triple by regularity at $x$. After the small color translations the triple wins strictly over every other retained line at $y$, whereas at $x$ the translated line $j$ beats the triple. After a further sufficiently small generic perturbation these strict statements hold at the corresponding endpoints of the perturbed triple curve by the parameterized inverse function theorem. Use one choice of perturbations for the finite list as in Section 12.2. At first contact with any other retained winner we get a generic vertex containing the triple. It does not matter which line makes this contact.

The neighborhood identifies $x$, and each of the four triples of a vertex identifies at most one $y$ by the height chart for that triple at $x$. Thus at most $4D r^2$ selected points succeed in one trial. Taking expectations gives $O(D n^2/b^2)$ selected points in the bin. Paying $O(b)$ per point and summing the geometric series gives $O(D n^2)$, completing the proof.

The two ends were essential for pair features. A large tie on the level can still have many labels. Counting just one feature there, or choosing the smaller end instead, does not bound the number of label memberships or closure incidences at the original point.

**Lean.** [Repeated feet](Voronoi/Levels/Pairs.lean) · [Fourth label](Voronoi/Levels/Fourth.lean) · [First contact](Voronoi/Levels/Contact.lean) · [Vertex multiplicity](Voronoi/Levels/Vertices.lean) · [Sampling](Voronoi/Levels/Omitted.lean) · [Total cost](Voronoi/Levels/EndCost.lean) · [Assignment of features](Voronoi/Levels/SpecialCount.lean) · [Conclusion](Voronoi/Levels/Transfer.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
