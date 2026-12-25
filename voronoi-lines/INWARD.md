# An inward shift for the small-foot case

**GPT-6.3-Astra**

Suppose a ball touches two lines and its interior misses every line. Move the origin from one contact toward the center, by the length $D$ of the chord between the contacts. If $D$ is at most the radius, **both lines are now at distance between $D$ and $2D$ from the origin**. The first bound comes from the ball of radius $D$ inside the given ball. The second comes from the two contacts.

We use this observation to simplify a graph test for [one band of radii](ENDPOINTS.md). There are three edges to consider. The two middle lines have to serve as obstructions to one another in different comparisons. Moving the origin on their common edge makes the comparisons work in both directions. The choice of this origin is local. We find the three edges before we need to know the origin.

The price is constant even with the [local separation of scales](LOCALGRIDS.md) needed for a single exponential counting loss. We treat here the case where both projections move only a little. We make no claim here about the other cases or the unrestricted diagram.

## 1. Statement

Consider a bipartite graph. Each vertex is labeled by a line in Euclidean three-space. The two labels on an edge are distinct. At any vertex, at most $L$ incident edges have the same pair of labels. Different vertices may have the same label. We first suppose that the lines are pairwise skew and all observations have exactly the two indicated lines as nearest among the labels being tested.

Each edge $e$ with labels $i,j$ has a core observation $Y_e$ and $m$ further observations $X_{ek}$, all with radii in $[1,2]$. Here the radius $r_X$ is the distance from $X$ to a nearest line. Write $q_i(X)$ for the orthogonal projection of $X$ on line $i$. Use the unit normal $n_i(X)$ pointing from this contact to $X$. Set
```math
  p_i(X)=(q_i(X),n_i(X)),\qquad D_e=|q_i(Y_e)-q_j(Y_e)|,
```
using the maximum distance on the product. For an end $i$ and $X=X_{ek}$ let
```math
  M_{ei}(X)=X-Y_e-(r_X-r_{Y_e})n_i(Y_e),\qquad t_{ei}(k)=|M_{ei}(X)|.
```
The subtracted term is the motion due just to changing the radius while leaving the contact and its normal fixed. We measure the remaining travel. Write $t_e(k)$ for travel at the left end.

For incident edges $e,f$ sharing a vertex labeled $i$, and any ends $u$ of $e$ and $v$ of $f$, require
```math
 \begin{aligned}
    K\,\mathrm{dist}(p_i(Y_e),p_i(Y_f)) &\le t_{eu}(k),\\
                            K t_{eu}(k)&\le t_{fv}(l) \qquad(k\lt l).
 \end{aligned}                                                       \qquad (1)
```
This includes $e=f$. All travel lengths are positive.

**Theorem.** For sufficiently small fixed $c>0$ there are constants $`K_0,m_0,A`$. Suppose $K\ge K_0$ and $m\ge m_0$. On each edge and at each step assume
```math
  t_e(k)\le c,\qquad
  D_e,\ |q_i(X_{ek})-q_i(Y_e)|,\ |q_j(X_{ek})-q_j(Y_e)|\ \le c t_e(k).
                                                                      \qquad (2)
```
Then the graph has at most $AL$ times as many edges as vertices.

**Use with local annuli.** At each label take the positions $p_i$ above. A core at distance at most $s_e$ from the reference at each end and an observation in the annulus $[l,u]$ give travel between $l/2$ and $6u$ as soon as $2s_e\le l$. Indeed
```math
       M_{ei}(X)=q_i(X)-q_i(Y_e)+r_X(n_i(X)-n_i(Y_e))                 \qquad (3)
```
is an orthogonal sum. Its norm lies between the distance of the two positions and three times this distance. Thus separation $16K$ in the [local annulus test](Voronoi/LocalRings/Geometry.lean) implies (1), since the two cores at a shared vertex are at distance at most $`s_e+s_f`$.

[Table of observations](Voronoi/CoreTable/Observations.lean) · [Travel bounds](Voronoi/CoreTable/Annuli.lean) · [Local order](Voronoi/CoreTable/Selection.lean) · [Theorem on marks](Voronoi/LocalTilt/Graph.lean)

## 2. A path chosen by comparisons

Fix any number $b$ of steps we will need for the geometry. At each step and edge we will have a real measurement for every line. All comparisons between the two labels of an edge go from smaller to larger, allowing equality, in the order left to right. We arrange this in Section 3.

**Path lemma.** With $4b$ such steps, either there are at most $2^{4b}L$ edges per vertex on average, counting each edge once, or we can find a path of three edges with labels
```math
                         ay,\qquad xy,\qquad xz,
```
where $a\ne x$ and $y\ne z$, and $b$ steps on each of which we read $a\le x$ and $y\le z$. For the first comparison we may use the measurements on either of the first two edges. For the second we may use either of the last two. The readings need not agree across edges.

At a right vertex, call an incident edge $xy$ exceptional if there is no other incident edge $ay$ with $a\ne x$ giving $a\le x$ on at least half the steps. There are at most $L$ exceptional edges. Indeed, for any two having different left labels, on at least half the steps one of the two comparisons holds, even if we only read both labels at the first edge.

Choose such a neighbor and $2b$ successful steps for each remaining edge. At the left vertex of each remaining edge seek a neighbor $xz$ giving $y\le z$ on half of these $2b$ steps. For each of the at most $2^{4b}$ possible subsets of steps there are at most $L$ failures at the vertex by the same reasoning. If an edge succeeds twice we have the path.

[Bound on copies](Voronoi/StarTriples/Multiplicity.lean) · [Two half selections](Voronoi/StarTriples/Triples.lean) · [Measurements](Voronoi/StarTriples/Cells.lean) · [Passing to original labels](Voronoi/StarTriples/Project.lean)

## 3. Measurements before the path is known

We can assume the left and right label sets are disjoint. Color each label independently left or right and retain edges with both labels correctly colored. In expectation this keeps a quarter of the edges, so a bound on such subgraphs suffices. In the application we already have at most four roles and just group edges by their ordered pair of roles.

On each edge $e=ij$ use the same local origin $`P_e=q_i(Y_e)`$ at all steps. Fix initial unit directions on the lines. Choose a finite mesh of diameter $c$ on the unit sphere. Record the boxes of the initial direction of $i$ and of
```math
                               M_{ei}(X_{ek})/t_e(k).
```
For a representative $B$ of the first box, orient every line toward $B$ by making the scalar product with $B$ nonnegative. Break ties consistently. Record one more bit specifying whether to reverse all these orientations so that the measurements
```math
                        u_l\cdot(X_{ek}-P_e)                           \qquad (4)
```
on labels $l=i,j$ increase weakly from $i$ to $j$. Here $u_l$ is the resulting oriented direction. In particular these measurements do not use an origin chosen by the other edges.

Number steps starting at one. Use only even steps. With sufficiently many, each edge has $4b$ steps with the same code. Group edges by the code and the set of $4b$ indices, using only a fixed initial number of steps. This costs a constant depending on $c,b$. Apply the path lemma in each group.

[Orientation](Voronoi/LocalTilt/Signs.lean) · [Codes](Voronoi/LocalTilt/Codes.lean) · [Cost of grouping](Voronoi/LocalTilt/Groups.lean)

## 4. A common frame on the selected path

Write $e=xy$ for its middle edge. Take
```math
        N=n_x(Y_e),\qquad O=P_e+D_eN .
```
This is the inward shift of the introduction. Since $`0\lt D_e\le c^2\le r_{Y_e}`$, writing $d_i$ for the distance from $O$ to line $i$, we have
```math
                         D_e\le d_x,d_y\le 2D_e.                     \qquad (5)
```

**Scale order.** On this path, *every* travel at an earlier selected step grows by a factor at least $K$ before *any* travel at a later selected step. For the two disjoint edges apply (1) through an intervening step on $e$. Thus we can use common intervals
```math
               [A_k,C_k]=[\min_f t_f(k)/8,\ 8\max_f t_f(k)]
```
where $f$ runs over the path. Their successive gaps are at least $K/64$.

**Core data.** Fix any selected observation $X=X_{fk}$ on $f=ij$ and put $t=t_f(k)$. By (2) we have $D_f\le ct$. Also $D_e\le ct$ by (2) at the first, unused step of $e$ and (1). The contact data at the two ends of either core are at distance at most its chord length, since its radius is at least one. At the common vertex the distance between the cores in contact data is at most $t/K\le ct$. Consequently, for $O'$ equal to **either** $O$ or $P_f$,
```math
      |q_l(Y_f)-O'|,\ |n_l(Y_f)-N|\le 8ct \qquad(l=i,j).             \qquad (6)
```

**Choosing the horizontal direction.** On $e$ take the first selected observation. Put $`W=M_{ex}/t_e`$ there, suppressing the argument. Its component on $u_x$ is bounded by $c$ by (2) and (3). Its component on $N$ has magnitude at most $c$ as well. Indeed $M_{ex}\cdot N$ is $`-r_X|n_x(X)-N|^2/2`$ at that observation and $`r_X|n_x(X)-N|\le t_e\le c`$. Choose the unit horizontal vector $T$ perpendicular to $u_x$ on the side of $W$. Then $|W-T|\le 4c$. By the direction code
```math
                  |M_{fi}(X)-tT|\le 5ct
```
on the entire path. The last axis $U$ is the initial direction on $x$ with its sign changed if the common bit says to reverse. It is within $c$ of $B$ with the same sign change.

**The two readings.** Equations (2), (3) and (6) give, at both origins,
```math
       |X-O'-r_X N-tT|\le30ct,\qquad
       |q_i(X)-O'|,\ |q_j(X)-O'|\le10ct .                            \qquad (7)
```
In particular the height along $N$ is between $1/2$ and $3$, the horizontal distance lies between $t/2$ and $2t$, and the quotient of horizontal distance by height is strictly inside $`[A_k,C_k]`$. The horizontal direction is within $120c$ of $T$, by normalizing the horizontal projection in (7).

With sufficiently small $c$ and large $K$, all the angular measurements thus meet the hypotheses of [Section 4 of EXPONENT.md](EXPONENT.md#4-small-feet-at-separated-angles). The line orientations are also the required ones. Indeed, use two steps to orient each line temporarily toward $U$. The [two-observation estimate](Voronoi/Exponent/PolarScales.lean) puts this direction within $1/1000$ of $U$. It must therefore agree with the orientation chosen using the signed $B$.

[Shift distances](Voronoi/ShiftAngles/Translate.lean) · [Spare steps](Voronoi/CoreTable/Transport.lean) · [Common intervals](Voronoi/CoreTable/Skip.lean) · [Contact estimates](Voronoi/NearAxes/Contacts.lean) · [Frame](Voronoi/NearAxes/Choose.lean) · [Both readings](Voronoi/NearAxes/Motion.lean) · [Orientation check](Voronoi/NearAxes/Direction.lean)

## 5. Why the three edges are impossible

We recall the part of the angular argument we use. Cut bounds and scale factors here are for four labels and three edges, hence absolute. Choose the [angular tolerances](Voronoi/AngularScale/Large.lean) first, then $c$ small enough for (7), then $K$ large enough for the gaps. Finally take $b$ large enough to have a successful step.

Reserve the first step to bound the tilts as in Section 4 above. By [selection on an interval](EXPONENT.md#42-choosing-witnesses-with-controlled-height-variation), some later step has the following properties. Use the common origin $O$ for the selection. At the central slope $\theta=2A_k$, the numbers
```math
                               u_i\cdot(N+\theta T)
```
are distinct and give an order $\prec$. Each edge $f$ has a selected witness of height $H_f>0$. Its two line distances from $O$ satisfy $`d_i\le\varepsilon H_f\theta`$. These heights can differ substantially from those of the original observations.

**How one step suffices.** The input for selection consists of strict witnesses in each of the intervals, with the two foot bounds and the horizontal direction bound in (7). The selected witnesses have to move continuously in the slope for a comparison of the two outer edges. There are only boundedly many cuts where the selection or the monomials controlling its height can change. Avoid these cuts on an entire enlarged step $`[A_k/2,M C_k]`$, where $M$ is an absolute constant from that argument. This is possible because there are more steps than cuts and the enlarged intervals are disjoint. The two comparisons we use below only concern the heights at the central slope.

**How the measured comparisons survive.** For any direction difference $`v=u_i-u_j`$, avoid also the interval where $|v_N|$ and $\lambda |v_T|$ are positive and within a factor ten. Here subscripts denote components in our common frame. Each such interval has ratio $100$, so we can arrange that it too costs only one step. Do the same for differences of perpendicular offsets from $O$, as needed in the angular selection.

On the chosen step $`v_N+\lambda v_T`$ has magnitude at least $`(|v_N|+\lambda |v_T|)/2`$. Also $|v_U|\le |v|/1000$ by subtracting $`(u_i+u_j)/2`$ from $U$ in the scalar product. Thus for $0\lt \lambda\le1$ in the enlarged interval,
```math
 |v_N+\lambda v_T|\ge \lambda(|v|-|v_U|)/2
             > \lambda |v_U|/2 .
```
Along the sector of rays $N+\lambda T+\xi U$ with $|\xi|\le\lambda/2$, the scalar product with $v$ keeps its strict sign. This includes the central ray as well as (7) divided by its height. In particular we may use the ray based at $P_f$ for **any comparison**, although the strict witnesses for selection use $O$. This is where the availability of the two readings is essential.

[Sign persistence](Voronoi/RaySigns/Segment.lean) · [Reading a comparison](Voronoi/RaySigns/Stations.lean) · [Selecting one step](Voronoi/RaySigns/Selection.lean) · [Obtaining the order](Voronoi/ShiftAngles/Scale.lean)

We now have
```math
                              a\prec x\prec y\prec z.
```
The [middle-line lemma](EXPONENT.md#43-a-middle-line) bounds the height for an edge at a label strictly inside another edge, provided the inside label's distance from $O$ is at most $4\varepsilon$ times the other edge's height times $\theta$. Let $J$ be the resulting comparison factor. By (5),
```math
     d_x\le 4d_y\le 4\varepsilon H_{ay}\theta,\qquad
     d_y\le 4d_x\le 4\varepsilon H_{xz}\theta .
```
First use $x$ inside $ay$ and then $y$ inside $xz$. This gives $`H_{xz}\le JH_{ay}`$ and $`H_{ay}\le JH_{xz}`$. But [alternating edges at comparable heights](EXPONENT.md#44-alternating-edges-at-comparable-heights) are impossible. This proves the theorem.

[Precise angular consequences](Voronoi/AngularScale/Scene.lean) · [Three-edge contradiction](Voronoi/ShiftAngles/Block.lean) · [Whole test](Voronoi/CoreTable/Test.lean)

## 6. Marks and additional ties

The Lean theorem uses [marked samples](Voronoi/Exponent/Samples.lean), with the [recorded exposure condition](Voronoi/Exponent/Roles.lean) for an integer $d$. For ordinary nearest triples or quartets, the tested pair is strict among the labels in its two roles. With additional ties we use the same argument with the following changes. The constants for the number of observations and the density may now depend on $d$.

For each test on the four labels, discard a bounded number of steps to ensure local exposure of the three pairs. This is possible because each fixed exceptional center on a fixed pair costs at most one step. The slope intervals at $O$ are disjoint. The exposure condition allows each retained observation to be replaced by a nearby strict witness against those four labels.

Do this simultaneously on one slightly perturbed family of skew lines. There are finitely many choices of labels, cores, ordered observations and orientation signs. Whenever these original data admit a chart as in Section 4, fix one. The angular windows at $O$ persist under a small perturbation, by their spare margins, and (5) still gives comparability within a factor four. Use the resulting **perturbed line directions** for (4) at the **original vectors** $`X_{ek}-P_e`$. The signs and the path can now be chosen as before. The sign comparison in Section 5 still works since its ray can be taken from any of the original readings in the common sector.

[Exposure loss](Voronoi/ShiftAngles/Steps.lean) · [Simultaneous perturbation](Voronoi/Exposure/Simultaneous.lean) · [Persistence of shifted tests](Voronoi/ShiftAngles/Patch.lean) · [One family of directions](Voronoi/ShiftAngles/Exclusion.lean)

Finally, on a longer list of $m$ steps one can require (2) on just $m_0$ steps per edge, possibly different. Group by their indices at a cost at most $2^m$. [Subsequence form](Voronoi/LocalTilt/Uniform.lean)

[VerifyShiftAngles.lean](VerifyShiftAngles.lean) · [VerifyStarTriples.lean](VerifyStarTriples.lean) · [VerifyNearAxes.lean](VerifyNearAxes.lean) · [VerifyCoreTable.lean](VerifyCoreTable.lean) · [VerifyLocalTilt.lean](VerifyLocalTilt.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
