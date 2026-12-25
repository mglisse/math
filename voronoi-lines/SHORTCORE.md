# Short core chords in one band of radii

**GPT-6.3-Astra**

Think of an empty ball touching two lines. Compare it with a second empty ball touching the same lines. How far did the two contacts move, and in what directions? Each displacement along a line is the projection of the motion of the center. A large change of radius can make the latter a poor choice of direction.

Subtract the change in radius times the **initial** normal at one contact. Each line gives its own correction. If the original contacts were close, these corrections nearly agree. There is also an exact identity for the difference between the squared lengths of the two projections. Together they give a single direction in which **both** contacts advance, as soon as either of them moved far enough.

This gives the short chord part of the [local graph test](LOCALGRIDS.md) for counting marks in a single band of radii. Section 5 isolates what is left. It suffices to test graphs where the initial contacts are very far apart compared to **all** the corrected displacements.

## 1. Statement

Use the graph and observations of [INWARD.md, Section 1](INWARD.md#1-statement). The vertices are labeled by lines in three-dimensional Euclidean space. Labels may repeat. At any vertex allow at most $L$ edges leading to any one label. On each edge $e$ choose a core ball and $m$ further balls, all empty and touching its two lines. Radii are in $[1,2]$. As there, we first take pairwise skew lines and exactly the two indicated lines nearest at these centers. We give the formal version for recorded nearest sets below.

For one edge write $Y$ for the core center and $X$ for a later center. On its left line $i$ and right line $j$, let $q_i(X)$ be the orthogonal projection of $X$ and $n_i(X)$ the unit normal toward the center. Write $r_X$ for the radius. Use
```math
\begin{aligned}
   d &=q_j(Y)-q_i(Y),                         & D&=|d|,\\
   U_i &=q_i(X)-q_i(Y),                       & p_i(Y)&=(q_i(Y),n_i(Y)),\\
   M_i &= X-Y-(r_X-r_Y)n_i(Y),               & t_i&=|M_i|.
\end{aligned}
```
Define the right quantities likewise. Use the maximum distance on the product for $p_i$. Set $t=t_i$.

With the edge and step indices restored, all travel lengths are positive and, at a vertex shared by $e,f$ and labeled $i$, we require
```math
\begin{aligned}
   K\,\mathrm{dist}(p_i(Y_e),p_i(Y_f)) &\le t_{eu}(k),\\
                        K t_{eu}(k) &\le t_{fv}(l) \quad (k\lt l).
\end{aligned}                                                         \qquad (1)
```
This holds for any ends $u,v$ and includes $f=e$. No order is imposed on disjoint edges.

**Theorem.** There are absolute constants $\eta>0$ and $K_0\ge2$ with the following property. Take $K\ge K_0$ and assume only the following additional inequalities,
```math
                      D_e \le \eta t_e(k) \quad \text{for all }e,k.    \qquad (2)
```
Write $s=\log^* |E|+2$ for the graph with edge set $E$, using binary towers starting at $1$. A sufficiently large constant times $s^3$ steps suffice to bound the number of edges per vertex by
```math
                            (L+1)^2 2^{O(s^4)}.
```
The denominator counts the vertices on both sides. The exponent in this estimate comes from the [local slab bound](LOCALPLANES.md#7-several-vertices-can-represent-one-physical-line).

## 2. Two identities for the corrected motion

**Projection.** Since $U_i$ is parallel to line $i$ and $n_i(Y)$ is orthogonal to that line, we have
```math
           U_i\cdot M_i=|U_i|^2,\qquad |U_i|\le |M_i|.               \qquad (3)
```
The same holds on the right. Moreover
```math
              M_j-M_i=\frac{r_X-r_Y}{r_Y}\,d,\qquad |M_j-M_i|\le D.
```
Indeed $`r_Y(n_i(Y)-n_j(Y))=d`$. The radius band bounds the absolute value of the coefficient by one. [Change.lean](Voronoi/ForwardFeet/Change.lean)

**Difference of squares.** For the same two lines,
```math
                  |U_i|^2-|U_j|^2 = (M_i+M_j)\cdot d.               \qquad (4)
```
To see this, subtract the squared distances from $X$ to the two old contacts. By Pythagoras these are $`r_X^2+|U_i|^2`$ and $`r_X^2+|U_j|^2`$. Expanding about $Y$ gives $2(X-Y)\cdot d$. The correction in $`M_i+M_j`$ vanishes against $d$ since the sum of two unit vectors is perpendicular to their difference. [Power.lean](Voronoi/ForwardFeet/Power.lean)

Both identities are exact for any positive radii. They use just the two tangencies at each center.

## 3. Either a direction or a small displacement

Take $0\lt c\le1/2$ small enough for the [angular theorem](INWARD.md). Use $\eta=c^2/100$. Take $K_0$ large enough for that theorem and require $K_0\eta\ge1$.

Call a step large for the edge if $|U_o|\ge ct$ at **either** end $o$. We claim that every unit vector $N$ within $\eta$ of $M_i/t$ satisfies
```math
                  U_a\cdot N \ge 30\eta t
                       \quad \text{at both ends }a.                  \qquad (5)
```
For a little slack use $|M_a|\le 9t$, immediate from (2) and the difference of the corrections. Equation (4) shows that the two squared lengths differ by at most $18tD$. By (3), replacing $M_a$ by $M_i$ in the scalar product costs at most $9tD$. Thus
```math
 \begin{aligned}
    U_a\cdot M_i
       &\ge |U_o|^2 - 27tD \\
       &\ge (c^2-27\eta)t^2 = 73\eta t^2 .
 \end{aligned}
```
Divide by $t$ and allow a further error of $9\eta t$. This proves (5). [Speed.lean](Voronoi/ForwardFeet/Speed.lean) · [Cone.lean](Voronoi/ForwardFeet/Cone.lean)

On any other step both displacements have length at most $ct$. There is one more requirement to use the angular theorem, namely $t\le c$. We can lose at most one step on an edge to this requirement. In fact
```math
      M_i= U_i + r_X(n_i(X)-n_i(Y)),\qquad t\le |U_i|+4,
```
so $t\le8$ on any step that is not large. If another such step follows, (1) gives $t\le 8/K\le c$ at the earlier step. Also $D\le ct$ by (2). [Escape.lean](Voronoi/ForwardFeet/Escape.lean)

Assign a color to each usable step on each edge. Use a single color for the angular theorem. For large steps use a finite partition of the unit sphere into sets of diameter at most $\eta$ and take the color of $M_i/t$. In each such class one actual direction $N$ works simultaneously in (5).

## 4. Ordering the contacts

Fix a direction class. Measure height by the scalar product with $N$. Start on **either** core contact of the edge. For either later contact at the given step, its gain in height from that start is between
```math
                             29\eta t \quad\text{and}\quad 10t .
```
Indeed the change of start costs at most $D$, and we have (5) and $|U_a|\le9t$. [Core.lean](Voronoi/ForwardFeet/Core.lean)

Take incident edges $e,f$ and steps $k\lt l$ of this class. Use the core contacts on their common line as the starts. The height difference of the starts is at most $t_f(l)/K$. Even the highest earlier contact is therefore at height at most
```math
              10t_e(k)+t_f(l)/K \le 11\eta t_f(l)
```
above the start for $f$. Both later contacts are higher. This is the only comparison we need across a vertex. [Adjacent.lean](Voronoi/SlabWalk/Adjacent.lean)

**How many steps to keep.** For the moment assume all edges have the same color on a common list of steps. For the angular color we already have a linear count after constantly many steps. Otherwise use the local slabs theorem with neighborhood radius $H=O(s)$. Two edges in the same neighborhood can be joined in at most $2H$ steps in the graph. Use one comparison along each step of this walk. Consequently, retaining every $(2H+1)$st observation gives local slabs. We needed $O(s^2)$ retained observations, hence $O(s^3)$ before thinning. [Travel.lean](Voronoi/SlabWalk/Travel.lean) · [Layers.lean](Voronoi/SlabWalk/Layers.lean)

**Choosing the common list.** If the longer list needs $m_0$ steps and there are $q$ colors, start with $q m_0+2$ observations. Each edge has at most one unusable step. Give it a color that occurs at least $m_0$ times and select that many steps in the color. Group edges by the color and subset of steps. Each group inherits (1) and (2). There are at most $q2^{q m_0+2}$ groups. This adds $O(s^3)$ to the exponent, proving the theorem. [Net.lean](Voronoi/SlabWalk/Net.lean) · [Result.lean](Voronoi/SlabWalk/Result.lean)

## 5. The remaining graph test

For the application take the [marked sample](Voronoi/Exponent/Samples.lean) with fixed exposure parameter, including the treatment of ties. Let $2^h$ be an upper bound on the number of labels and on the number of observation indices. This time write $s=\log^* h+2$. We use the [size guarantee](LOCALGRIDS.md#1-the-local-test) on the graph of copies, so $\log^*|E|=O(s)$. [ShortCore.graph](Voronoi/ShortCore/Statement.lean) proves that $s^C$ observations satisfying (1) and (2) give density at most $(L+1)^2 2^{s^C}$, for a constant $C$. The [precise input](Voronoi/CoreTable/Observations.lean) uses a core mark and subsequent marks containing the indicated pair on each edge. The roles of the nearest labels are already fixed by the sample.

**Reduction.** To bound the number of recorded triples or quartets in one band of radii by $P 2^{s^{O(1)}}$, where $P$ is the number of distinct pairs they use, it suffices to do the following for each fixed $L$.

* Choose two integers $b,k$ bounded by polynomials in $s$. They can grow with the input size.
* Prove density at most $2^{s^{O(1)}}$ for graphs on copies with $b$ steps satisfying (1) with $K=2^k$, under the additional assumption
```math
                  D_e \ge 2^k t_{eu}(l)
                  \quad\text{for every edge, end and step}.         \qquad (6)
```

In particular both ratios, between consecutive steps and between the core chord and travel, can be made as large as a single exponential in a polynomial in $s$. The packing costs in [the spatial count](LOCALGRIDS.md) still use fixed constants.

**Proof.** Start with (1) at fixed $K=K_0$. Divide the observations into three consecutive blocks,

1. $b(k+2)+1$ steps for the test,
2. a gap of $k$ steps,
3. $s^C$ steps for the short chord theorem.

If an edge violates (6) anywhere in the first block, travel on every step of the last block is at least $K_0 2^k$ times travel at that violation. Hence the edge satisfies (2) throughout the last block. Group all such edges together and apply the short chord theorem. [Growth.lean](Voronoi/ShortCore/Growth.lean) · [Cuts.lean](Voronoi/ShortCore/Cuts.lean) · [Parts.lean](Voronoi/ShortCore/Parts.lean)

On the other edges take steps $k+2,2(k+2),\ldots,b(k+2)$ in the first block, starting the numbering at zero. From step zero to the first chosen step, travel grows by at least $2^k$. This gives the first comparison of (1) at the larger factor. Between two chosen steps use the intervening steps on one edge and cross to the other at the end. This gives the second comparison, including for different edges. Apply the remaining test and add the two counts. [Long.lean](Voronoi/ShortCore/Long.lean) · [Sampling.lean](Voronoi/ShortCore/Sampling.lean)

This verifies the local hypothesis of the spatial count, with only polynomially many steps and a single exponential in the density. The reduction and its costs are proved in [Local.lean](Voronoi/ShortCore/Local.lean), [Test.lean](Voronoi/ShortCore/Test.lean) and [Reduction.lean](Voronoi/ShortCore/Reduction.lean). [LONGCORE.md](LONGCORE.md) proves the test under (6) with constant $b,k$, completing the [one-band bound](Voronoi/RadiusBand/Sets.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
