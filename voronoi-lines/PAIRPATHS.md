# Short and long chords on a common path

**GPT-6.3-Astra**

When two contacts on an empty sphere are close, assigning the whole sphere a single spatial scale can hide a useful comparison. We give each pair the scale of its own chord, up to a constant. This note uses [a counting lemma for paths](PATHGRID.md) to do so while keeping a single exponential in a polynomial in $\log^* n$.

## 1. Statement

Take $n\ge1$ pairwise skew lines in Euclidean three-space. Let $\mathcal M$ be a family of distinct sets of three or four lines, each realized as the **exact** nearest lines at a point $X$. Choose one such point per set. We call it a mark and its nearest lines the winners. Write $P$ for the number of unordered pairs used by $\mathcal M$.

At a mark, $q_x$ denotes the orthogonal projection of $X$ on winning line $x$. The chord $xy$ joins $q_x$ to $q_y$. Write $d$ for the diameter of all contacts, $h$ for the maximum distance of a contact to a winning line, and $\alpha=h/d$. For two different winners $x,y$ with unit directions $`u_x,u_y`$ put
```math
\begin{aligned}
 L &= |q_x-q_y|,\\
 W &= \max\{\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)\},\\
 \sigma &= \min\{|u_x-u_y|,|u_x+u_y|\}.
\end{aligned}
```

**Theorem.** Fix $K\ge1$. Suppose every chord at every mark satisfies at least one of
```math
\begin{array}{ll}
 \text{Long} & d\le K L ,\\
 \text{Sufficient width} & \max\{\alpha L,\sigma d\}\le K W ,\\
 \text{Sufficient angle} & \alpha\le K\sigma .
\end{array}
```
For a quartet suppose also that deleting some one contact leaves diameter at most $K$ times the original shortest length. Then for a constant $C$ depending only on $K$,
```math
                     |\mathcal M|\le P\,2^{(\log^* n+2)^C}.
```
Here $\log^* n$ is the least height of a binary tower reaching $n$, starting at $1$. For triples it suffices to check a shortest chord, increasing $K$ to at least two. The other lengths are at least $d/2$.

[Lean theorem on affine subspaces](Voronoi/ShortRows/Count.lean) · [Axiom checks](VerifyShortRows.lean) · [Earlier bound with the same hypotheses](OPPOSITE.md)

**What changes in the proof.** The old estimates on the *turn* of a normal are still sufficient. The new ingredient is the use of spatial separation **at each vertex of a graph**. Thus a pair can use a small scale even when another pair of the same mark uses a large scale. Sections 2 and 3 explain the two inputs we need from geometry. Section 4 converts the counting lemma's test to these inputs.

## 2. A path for one mark

Fix the constants in the following order. For the long chord argument take $c=1/20$ and choose the constants for the arm and angle comparisons in [SEPARATED.md](SEPARATED.md#2-what-one-edge-tells-us). Take a sufficiently large $M$ for the tests of [OPPOSITE.md](OPPOSITE.md#3-where-to-use-the-estimate), then a sufficiently small $\eta>0$ depending on $M,K$. All subsequent cap sizes can be as small as needed.

Separate triples and quartets. By [the separated contact bound](SEPARATED.md) we may put aside the marks with shortest length $\ell\ge\eta d/K$. In the remaining marks one winner is isolated and the other contacts form a cluster of diameter at most $K\ell$. For triples take a closest pair. For quartets use the deletion hypothesis. In either case every chord from the isolated contact to the cluster has length at least $d/2$, by the triangle inequality. Call these chords long and all chords within the cluster short.

Use the [broad case and cap reductions](Voronoi/ThinSamples/Reduce.lean). We can assume $\alpha$ is arbitrarily small, and all directions after orientation lie in one small cap, all inward contact normals in another. As usual, give the winners distinct roles from a fixed set of three or four by [retaining a constant fraction of marks](Voronoi/Short/Marks.lean). Partition by the isolated role. Within each class **the type of a pair is fixed**. A winner in the cluster can use a short neighbor. For comparing two marks sharing a pair, use the other member of the pair whenever it is also in the cluster. Fix the test and a direction box per ordered pair of roles as in [the common cell comparison](OPPOSITE.md#4-shared-cells-and-the-top-of-a-path). [Obtaining patches](Voronoi/Soft/Selected.lean) · [Recording the choices](Voronoi/PathCharts/Faces.lean)

Use the [spatial path](Voronoi/Soft/Place.lean) centered about an endpoint of a shortest chord. Its top scale is a small fixed fraction of $d$, its bottom scale comparable with $\ell$. Assign a length $\lambda=L$ to a short pair and $\lambda=d$ to a long one. The bottom node serves every short pair and the top serves every long one. In either case the chosen cell $A$ has scale $r_A$ and center $x_A$ satisfying
```math
          r_A\le\lambda,\qquad 2\lambda\le C_0 r_A,\qquad
          |q_x-x_A|,|q_y-x_A|\le3\lambda                           \qquad (1)
```
for a constant $C_0\ge1$. Use distance $`\max\{|x_A-x_B|,|r_A-r_B|\}`$ on nodes.

The earlier [radius comparison](OPPOSITE.md#4-shared-cells-and-the-top-of-a-path) says that two marks sharing a pair whose paths meet have radii within a fixed factor. Give each subset of at least three winners the color consisting of its roles and the dyadic index of the radius. Pairs can all use one color. Thus overlap at one node costs a constant. Within a color we use the [one radius band theorem](LOCALGRIDS.md). To justify this for subsets, restrict the competitors to the stated roles. The subset is then the exact nearest set among these competitors, and we can keep its witnessing center. Choose just one witness per distinct subset. [Projection to roles](Voronoi/PathScales/Bills.lean) · [Cost of a color](Voronoi/PathScales/Radius.lean)

As in [the separated case](SEPARATED.md#1-the-test-to-be-passed), give each line two fields for the differences of directions and the volumes of pairs. Within each of boundedly many classes a pair determines both names. Thus the number of pairs of names is at most $P$. The number of names is at most $n^2$. The color rule still applies since at a mark each line has just one name and a pair determines those names throughout its class. [Counting with names](Voronoi/PathScales/Count.lean)

## 3. Two facts about returns

There is a large constant $G$, depending only on the fixed parameters, with the following properties.

**Short pairs.** At five observations of one short pair let the lengths grow by factors at least $G$. Then one specified endpoint cannot stay within $L/100$ of a fixed point at all five observations. This is the [five returns lemma](OPPOSITE.md#5-the-bottom-of-a-path). In fact its comparison
```math
                  10^{12}\alpha L^2\le d\max\{F,\sigma L\}
```
uses only one of the transverse distances $F$. To see why we have it, use the [choice of test](OPPOSITE.md#3-where-to-use-the-estimate). For a sufficiently large constant $A$ either both transverse distances are at least $\alpha L/(2A)$, or $\alpha\le K\sigma$. Taking $L/d\le\eta$ sufficiently small works for either choice of endpoint.

**Long pairs.** Take the bipartite graph in the [path test](PATHGRID.md#1-statement) on names, keeping only long edges. On edge $e$ there is an anchor $O_e$, an initial mark, and one mark per row. Assume the following conditions.

* The initial contacts are within $d_X/G$ of $O_e$ for every row $X$ on this edge. At every row one of the two tested contacts lies within $d_X/G$ of $O_e$ for **every** $X$ on the edge. The choice of endpoint can depend on the row.
* For incident edges $e,f$, including $e=f$, any row $X$ on $e$ and any later row $Y$ on $f$ satisfy $`G|O_e-O_f|\le d_X`$ and $`G d_X\le d_Y`$. Require the first inequality also at the last row.

Given sufficiently many rows, a constant suffices, the number of edges is at most a constant times the number of vertices. The constants can depend on the allowed number of neighbors with one partner line. [Long pair test](Voronoi/LongStars/Plan.lean) · [Application to the cluster](Voronoi/PathCharts/Buy.lean)

Here is why the proof for [separated contacts](SEPARATED.md#2-what-one-edge-tells-us) gives this fact even in the presence of the cluster. Select rows with the same side close to the anchor and fix that side first. The tested chord always has length at least $5c d$. The comparison at the other vertex and the [station argument](SEPARATED.md#4-from-radii-to-the-count) require just this length bound on the tested chord. Separation from **other** winners was used to obtain [the three alternatives for the first endpoint](Voronoi/Chords/Control.lean). These alternatives are the input to the selection that orders the radii. They are applied to a sequence on one edge in coordinates with one fixed origin. The [reserve observation](Voronoi/StarInputs/Reserve.lean) gives a common bound for the distance of the first foot to the origin throughout that sequence, at most $\eta$ times its smallest diameter.

If the first endpoint is isolated, every other contact is far enough from it, as before. If it is in the cluster, take a short neighbor. In the width case use the [projection estimate](SHORTCHORDS.md#6-the-top-of-a-path) with test length $M h$. In the angle case the [two point estimate](OPPOSITE.md#4-shared-cells-and-the-top-of-a-path) gives the direct turn bound with the same test length. Both apply at the common distance threshold just specified, and $M h$ dominates the required multiples of the direction gap times the diameter and of the offset of the pair at the chosen origin. These are precisely the two other alternatives. [All three cases](Voronoi/Soft/Ready.lean) · [Ordering the radii](Voronoi/StarSelect/Match.lean)

## 4. From the path test to returns

Use the graph test of [PATHGRID.md](PATHGRID.md#1-statement). An allowed node for a pair of names is a node satisfying (1) at some mark with this pair. We will take the separation factor to be $16H$, where $H$ is a sufficiently large constant. At a vertex the other line determines its name, so the bound on copies per partner is preserved upon projection to lines.

Each edge $e$ gets a core node $A_e$ and one node $A_{ie}$ per row. Let $O_e$ be the center of $A_e$. Put
```math
                     \rho_{ie}=\mathrm{dist}(A_{ie},A_e).
```
The core and row nodes have been measured from the reference at **either** vertex of the edge. Thus if the allowed row interval is $[l,u]$, the triangle inequality gives $l/2\le\rho_{ie}\le 2u$. Also the two core nodes on incident edges are both near the same vertex reference. The separation factor therefore gives, for incident $e,f$ and $i\lt j$,
```math
             H|O_e-O_f|\le\rho_{ie},\qquad H\rho_{ie}\le\rho_{jf}.       \qquad (2)
```
Again the first inequality holds at every row. [Comparisons](Voronoi/NodeRings/Gaps.lean)

**Discard the first row.** The scale of a node is at most twice its distance to any distinct node. Using the discarded row on the same edge gives $`H r_{A_e}\le 2\rho_{ie}`$ at all remaining rows. Thus the assigned core length satisfies $`H\lambda_{0e}\le C_0\rho_{ie}`$, where $0$ denotes the core. Similarly $`\lambda_{ie}\le C_0\rho_{ie}`$. For either tested contact $q$ at this row, write $v=|q-O_e|$. By (1),
```math
                     \rho_{ie}\le v+3\lambda_{ie},\qquad
                     v\le\rho_{ie}+3\lambda_{ie}.                    \qquad (3)
```
Indeed the center displacement satisfies the first bound by the triangle inequality. If it is the difference of scales that gives $\rho_{ie}$, the core scale is already smaller than $\rho_{ie}$ for $H>2$, and the row scale is at most $\lambda_{ie}$. [From nodes to contacts](Voronoi/NodeRows/Setup.lean)

**Group the remaining rows into windows.** Take consecutive windows with a constant number of rows each, at least nine and enough for the long pair test. Use as many windows as required by the [radial lemma](STRIPSLICE.md#6-consequence-for-general-motions), polynomial in $2+\log^* n$. Call an edge pinned in a window if at every row in the window it has a tested contact with
```math
                  4Gv\le\rho_{je}\quad
                    \text{for every row }j\text{ in the window}.     \qquad (4)
```

First take the edges pinned in a given window. By (3) and (4), $`\rho_{ie}\le4\lambda_{ie}`$ throughout this window. Equations (1)–(4) now give, for $H\ge16 C_0 G$,
```math
\begin{aligned}
           4G\lambda_{0e}&\le\lambda_{ie},\\
           G|O_e-O_f|&\le\lambda_{ie},\\
           G\lambda_{ie}&\le\lambda_{jf}\quad(i\lt j).
\end{aligned}
```
Moreover each pinned contact is within $\lambda_{je}/G$ of $O_e$ for every $j$ in this window. A short edge would have five returns at the same end among nine rows. Thus all these edges are long. The assigned lengths on them are diameters, and (1) puts every core contact within $4\lambda_{0e}$ of $O_e$. The second fact of Section 3 pays for the graph. [Pinned positions](Voronoi/PathMoves/Ordered.lean) · [Eliminating short edges](Voronoi/PathLengths/Short.lean) · [Using the long edges](Voronoi/PathLengths/Pairs.lean)

Finally take all edges pinned in **no** window. In each window select a row separately on each edge where both contacts violate (4). Consider a selected contact $A$ in an earlier window on $e$ and a selected contact $B$ in a later window on an incident edge $f$. Write $i$ for the row of $A$. There is a row $j$ anywhere in the later window with $`4G|B-O_f|>\rho_{jf}`$. Therefore
```math
           |A-O_f|\le 5C_0\rho_{ie}
                    \le (5C_0/H)\rho_{jf}
                    \le (20C_0G/H)|B-O_f|.
```
Here the first inequality uses (2) and (3). Taking $H$ large gives the radial lemma. **No comparison with the diameter at $A$ is needed.** That is what allows us to use this estimate for a very short chord. [Escape from each window](Voronoi/PathMoves/Step.lean) · [Combined bound](Voronoi/PathMoves/Price.lean)

The total graph density is bounded by a single exponential in a polynomial in $2+\log^* n$. The row count is polynomial. The geometric constants were chosen independently of $n$ and of the number of copies of a partner. The path counting theorem now gives the stated result. [Two scales](Voronoi/PathScales/Cost.lean) · [Counting the clusters](Voronoi/PathCharts/Patches.lean) · [Removing the assumptions on the shortest length](Voronoi/ShortRows/Samples.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
