# Moving three contacts by tracking one

**GPT-6.3-Astra**

Suppose we want a short list of points for each pair of lines. At a nearest triple, each pair needs an entry near **some** contact of the triple. The entry may even be near the contact of the third line. This weak requirement is useful because every contact is within one contact diameter of every other one.

There is a difficulty with using [radial motion](STRIPSLICE.md#6-consequence-for-general-motions) to bound the number of entries. The test needs **both** contacts on a pair to move. The obvious position to track is a single point. If it moves far from a reference point, another contact may stay near the reference point forever.

We use the last of the three contacts in a spatial order. Passing from one observation to a block of a fixed number of observations solves the problem. The whole block need not move well. Only one triple in the block has to do so.

## 1. Point lists

We work with distinct [tested triples](QUARTETS.md#3-keeping-the-original-ties) on $n$ lines. Each triple comes with an empty ball and three contacts, the orthogonal projections of its center $X$ on the three lines. Write $d_X$ for their diameter, $P$ for the number of unordered pairs in the triples and $s=\log^\ast n$. Call a factor **small** if bounded by $2^{(s+2)^C}$ for an absolute $C$, allowing dependence on the fixed testing parameter. A product of a fixed number of small factors is still small.

**Point list lemma.** There is a list of points on each pair, with total length at most $P$ times a small factor. At every triple, for each of its three pairs, some point of the list lies within $d_X/2$ of at least one of the three contacts.

The points belong to the finite set of all contacts. A list is assigned to a pair. Its points may lie off both lines. The [formal statement](Voronoi/NormalLists/Points.lean) works in any subfamily with the induced tests.

Here is the tool we use from [the earlier construction](SPOTS.md#2-making-the-intervals). Split the triples into a bounded number of classes. In one class there is a spatial traversal of all contacts with two properties.

1. In the closed interval $I_X$ from the first to the last contact of a triple, every point is within $d_X/2$ of one of its contacts.
2. Every cell in a nested grid occupies a consecutive interval. For each ball of radius $r>0$, there is a level at which the ball meets at most a constant $M$ cells on the point set, each of diameter at most $4r$.

For example, use the shifted cubes in that construction. Keep every $k$th level for a fixed sufficiently large $k$, grouping triples by shift, residue and the set of occupied children. Visit the occupied child indices first at every node. This proves the first assertion. For the second, take the largest retained side length at most $r$. Its ratio to $r$ is bounded below. At very small scales use singletons. The [Lean construction](Voronoi/SpotLists/Layout.lean) uses nested nets, keeps every fourth level at scale ratio $16$ per level and allows one extra subdivision by a bit. [Grid estimate](Voronoi/SpotBands/Near.lean)

## 2. A ball has few crossings

Take any disjoint family of intervals $I_X$. Fix a point $O$ and $r>0$. Say that $X$ crosses if it has a contact within distance $r$ of $O$ and another at distance greater than $5r$.

**Crossing lemma.** At most $2M$ intervals cross.

Take the cells in property 2. For each crossing, the near contact belongs to one of the cells. The far contact has distance greater than $4r$ from the near one, so it lies outside the cell. Thus $I_X$ meets a cell interval and leaves it. At most two disjoint intervals can do this for a given cell, one at either end. Sum over the cells. [Proof](Voronoi/SpotBands/Few.lean)

**Block lemma.** Take $4M+1$ disjoint intervals whose last contacts are at distances in $[r,R]$ from $O$, where $0\lt r\le R$. One of the triples has **all** its contacts at distances in $[r/8,5R]$.

Discard crossings at $r/8$ and at $R$. At least one interval survives. Its last contact is beyond $5r/8$ and within $R$, which gives both bounds for every other contact. [Proof](Voronoi/SpotBands/Shell.lean)

The center $O$ and the two radii may be chosen after the intervals have been fixed. Even the choice of which contact is last is unimportant here. Its role is in the counting argument.

## 3. From single points to radial motion

For each pair separately, select the interval with earliest last contact and discard all intervals for that pair containing this contact. Repeat until none remain. The selected intervals are disjoint, and the set of their last contacts meets every original interval for this pair. Request the pair at each selected last contact, keeping its triple as a witness. Use the same order of contact points as times for every line. Many pairs may request a time. [Greedy choice](Voronoi/Lanes/Pick.lean) · [Retaining the witness](Voronoi/SpotLists/Marks.lean)

We verify the [local graph test](LOCALGRIDS.md#1-the-local-test) for the requests. Both positions of a request are the same point. Use a large constant $K$ and the separation $16K$ in the test. For each edge $e$ on copies of the lines, let $O_e$ be the selected last contact of its core request. Let $R_{ie}$ be the distance to $O_e$ of the last contact used at row $i$ on $e$. For incident edges $e,f$, including $e=f$, the hypotheses imply
```math
 R_{ie}>0,\qquad K |O_e-O_f|\le R_{ie},\qquad
 K R_{ie}\le R_{jf}\quad (i\lt j).                               \qquad (1)
```
Indeed the common endpoint has a reference point. In measuring either distance we can move from that reference to the core point of the edge at a cost at most the core radius. Both core radii are at most $1/(16K)$ times the lower endpoint of the earlier annulus. The upper endpoint of that annulus is at most $1/(16K)$ times the lower endpoint of the later one. [Comparison](Voronoi/NodeRings/Gaps.lean)

Group successive rows into blocks of $4M+1$. On an edge $e$, the distances in a block are strictly increasing by (1). They correspond to distinct selected intervals for that pair. Write $`r_e,R_e`$ for their minimum and maximum, measured from $O_e$. Use the block lemma to keep one triple in the block with all contacts at distances in $`[r_e/8,5R_e]`$ from $O_e$. Make this choice **separately on each edge**. [Selection](Voronoi/SpotMoves/Marked.lean)

Consider incident edges $e,f$, a retained contact $A$ in an earlier block on $e$ and a retained contact $B$ in a later block on $f$. Write $R_e$ for the earlier maximum and $r_f$ for the later minimum. Then
```math
 \begin{aligned}
  K|A-O_f|&\le K|A-O_e|+K|O_e-O_f|\\
          &\le 5K R_e+r_f\le 6r_f\le 48|B-O_f|.
 \end{aligned}
```
This holds for **either** choice of tested contact at either time. In particular all later distances are positive. Choose $K$ with $\varepsilon K\ge1000$ for the absolute $\varepsilon$ of the [radial lemma](STRIPSLICE.md#6-consequence-for-general-motions). That lemma requires $48/K\le\varepsilon/16$ and a polynomial in $s+2$ blocks. It gives a small bound on edges per vertex. Multiplying the required number of rows by $4M+1$ preserves the polynomial bound. The number of graph edges allowed in the radial lemma suffices by the [size convention](LOCALGRIDS.md#1-the-local-test).

[Distance calculation](Voronoi/SpotMoves/Wide.lean) · [Applying the radial lemma](Voronoi/SpotMoves/Test.lean) · [Number of rows and cost](Voronoi/SpotLists/Rate.lean)

## 4. Paying for the points

Use the [event estimate before rounding](PATHGRID.md#2-paying-for-repeated-observations). Given any event lists at the lines, take on each pair any subsequence of its requests separated by an event at each end, counting the boundary times. The total number taken is at most a small factor times $P+W$, where $W$ counts the events with their lines. The test needed for this estimate is exactly Section 3. Both positions coincide, so distances agree on a pair. The points at different times are distinct. Our traversal visits the cells of the chosen levels consecutively. As in the proof of that estimate one can take a fixed root of distance to turn the jumps of grid scales into doublings. Use the corresponding root of the separation, and then raise all inequalities in the graph test back to the original power. [Grid](Voronoi/SpotGrid/Scale.lean) · [Order](Voronoi/SpotGrid/Ranks.lean) · [Event bound](Voronoi/SpotGrid/Price.lean)

We spell out the payment since the total number of requests itself need not have this bound. Apply the [prices and rounding lemma](INTERVALS.md#2-paying-for-simultaneous-access) with the [coincident times convention](DOUBLE.md#2-lists-paths-and-three-geometric-tests). It gives directed intervals and individual pair records. Their total number is at most $P$ times a small factor. At every time each label has a small list of outgoing neighbors. Each request is served by a record there or a direction on an interval covering it. The [formal application](Voronoi/SpotLists/Ready.lean) works separately on three ordered pair roles and takes the union, with a constant factor.

For each pair store the points at the two ends of each of its directed intervals and at all its individual records. Call a pair missing at $X$ if it has no stored point in $I_X$. Some request for that pair lies in $I_X$, by the greedy choice. It must be served by a directed interval containing all of $I_X$, since neither end is in $I_X$.

If a pair is missing, choose such a direction with earliest start among the missing pairs. Delete its head from the triple. The remaining pair has a stored point in $I_X$ or has its own covering interval whose left endpoint lies between the chosen start and $I_X$. Either way it has a stored point at a time when the deleted label is available as an outgoing neighbor of one of its two labels. This identifies the triple from a pair with a stored point, a choice of endpoint and a small list. There are at most $P$ times a small factor such triples. Add an actual contact to each of their lists. All other triples are served by property 1 of Section 1. This proves the point list lemma after summing over the bounded partition.

[Reading a point in the interval](Voronoi/NormalLists/One.lean) · [Combining classes](Voronoi/NormalLists/Union.lean)

## 5. What the long and short pairs learn

We explain how the new cost enters [the list of normal directions](NORMALS.md#6-keeping-the-estimates-on-a-tree-of-normals). For this application the preceding reduction has distinguished a short pair $xy$ and two long pairs $xz,yz$. The position $P_X$ of a triple is its contact on $x$. A coarse cell in a spatial tree contains $P_X$ with room for all leaves within $3d_X$. The list of coarse cells is already given on each long pair. It is important to avoid taking its product with the list of points.

**Long pair.** Take a point $Z$ supplied by Section 1. It is within $3d_X/2$ of $P_X$. For each use of the same point on the same pair choose the same replacement, namely $P_Y$ for a use $Y$ of minimum diameter. It is within $3d_X$ of $P_X$ by the triangle inequality. The replacement is now a leaf of the tree. [Replacement](Voronoi/Condense/Possible.lean) · [Cost](Voronoi/Condense/Grid.lean)

Use the separation argument in [Section 6 of NORMALS.md](NORMALS.md#6-keeping-the-estimates-on-a-tree-of-normals). For a fixed choice among four colors it suffices to count a subfamily with positions in the same listed cell on the pair at distance greater than eight times the larger contact diameter. In the tree for the pair keep just its listed coarse cells and its replacement leaves. Charge each use to the first retained node strictly below its cell on the path to the replacement. This determines the retained parent. Two charges to one leaf would put the positions within six times the larger diameter. Two charges to one cell give the same contradiction with room to spare, since a strictly nested listed cell has diameter smaller than the parent observation's contact diameter, by the width comparison there. We pay the **sum** of the two list lengths. [Charging lemma](Voronoi/Condense/Charge.lean) · [Uniqueness](Voronoi/Condense/Select.lean) · [Long list](Voronoi/NormalLists/Long.lean)

**Short pair.** Here the spatial reduction already gives a name controlling the fine cell. There is one extra issue in the test on copies of lines. We may be given the order of the coarse cells while needing the order of the fine ones. Let $`x_i,y_i`$ be the two times in the traversal. We have $`x_i\le y_i`$. For successive observations with the same name on the same pair and $`x_i\lt x_j`$, the fine time $y_i$ is at most $x_j$. This [between condition](Voronoi/Inset/Visits.lean) follows from the large turn estimate in [Section 4 of NORMALS.md](NORMALS.md#4-names-on-the-short-pairs). Order the two radii. The fine node at the larger radius is above the coarse node at the smaller one. Thus the intervals from coarse to fine are ordered.

Retain alternate rows. For $i$ and $j$ in increasing retained rows on incident edges, take $i'$ in the intervening row on the edge of $i$. Then
```math
                  y_i\le x_{i'}\lt x_j\le y_j .
```
This [proves](Voronoi/InsetRows/Order.lean) exactly the comparisons needed by the [fine cell test](Voronoi/InsetRows/Test.lean). Doubling the number of rows does not alter the type of the bound. The [short list](Voronoi/InsetRows/Short.lean) and the long lists now have the same cost. [Combining them](Voronoi/NormalLists/Book.lean) and [using them in a traversal of directions](Voronoi/NormalLists/Ready.lean) take only a fixed number of further products and sums.

[VerifySpotGrid.lean](VerifySpotGrid.lean) · [VerifySpotBands.lean](VerifySpotBands.lean) · [VerifySpotMoves.lean](VerifySpotMoves.lean)

[VerifySpotLists.lean](VerifySpotLists.lean) · [VerifyInsetRows.lean](VerifyInsetRows.lean) · [VerifyNormalLists.lean](VerifyNormalLists.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
