# Moving pairs and a finite list of separators

**GPT-6.3-Astra**

How many pairs of lines can remain neighbors as both points of contact move through a succession of widely separated shells? The centers of the witnessing balls can be unrelated, even for consecutive observations of the same pair.

## 1. Statement

Let $G$ be a simple bipartite graph on $N$ pairwise skew lines in Euclidean three-space. Choose a common origin. Fix $b$ nonempty closed intervals $`[l_i,u_i]`$ of nonnegative radii, with $`l_{i+1}>100u_i`$.

For every edge $xy$ and every $i$, suppose some point $X$ has exactly $x,y$ as its nearest lines among all $N$. The orthogonal projections of $X$ onto these lines are the **feet** of this witness. Require the distances of both feet from the origin to lie in $`[l_i,u_i]`$.

Write $T_0=1$, $`T_{j+1}=2^{T_j}`$ and $`s=\log^* N=\min\{j:N\le T_j\}`$.

**Theorem.** There is an absolute integer $C$ such that
```math
 b\ge (s+2)^C\qquad\Longrightarrow\qquad
                  |E(G)|\le 2^{(s+2)^C}N .
```
More generally, for any nonnegative integer weights $w$ on the vertices,
```math
 \sum_{xy\in E(G)}\min(w(x),w(y))
       \le 2^{(s+2)^C}\sum_x w(x).
```
Indeed, apply the first bound to the graph induced by weights at least $j$ and sum over positive integers $j$. The hypotheses persist upon restriction. [Graph.lean](Voronoi/MovingPairs/Graph.lean) · [Weighted.lean](Voronoi/MovingPairs/Weighted.lean)

This removes one exponential from the density in [the earlier lemma](LOGSTAR.md#2-how-many-observations-of-a-moving-pair). The number of observations is still polynomial in $s+2$. We also get the estimate for the local tests used in the proof for arbitrary positions. Section 5 explains the distinction between those tests and the theorem above.

### What changes in the proof?

The [choice of direction](SLICES.md#1-choosing-a-common-direction) splits the problem in two. Orient each line in the direction in which its feet travel. To do so, record on each edge the signs of both feet along their lines, relative to the points closest to the origin. Group by the word of signs and pass to steps with the same two signs. After dropping the first such step, the unit vectors toward the feet are within $1/40$ of the oriented line directions. From a fixed finite set choose an axis making absolute scalar product at least $1/2$ with both directions. Group by this choice and the two signs of the scalar products.

* For equal signs, a plane perpendicular to the axis moves past the feet in succession. The [common direction argument](PIVOTS.md#5-contacts-traveling-in-a-common-direction) already gives the theorem in this case. It compares horizontal coordinates that are affine functions of height.
* For opposite signs, the plane through the origin perpendicular to the axis separates the feet. The [lifted slice](LOG.md#f3-the-lifted-slice-supplies-the-cuts) gives us real coordinates on this plane, ordered by direction. These coordinates can depend on arbitrarily chosen paths. Even bounding the number of changes in a single comparison between observations looks difficult.

Here is the way around this difficulty. We only need a **cut between two sets of path values**. Each set lies in a much simpler set of possible values at the given height. We can choose the cut from a fixed finite list of functions of height, even though the path values can vary arbitrarily inside the simple sets. We will fix the choices of just two such functions per edge. A cancellation then leaves only comparisons of functions from these lists.

## 2. A separator for arbitrary subsets

Let $P(a,t,z)$ be a fixed semialgebraic condition with parameters $a$ and two real variables. Think of $t$ as height and $z$ as position in a linearly ordered slice. Write $`P_{a,t}=\{z:P(a,t,z)\}`$.

**Separator lemma.** There are constants $n,m$ and functions $`F_1(a,t),\dots,F_n(a,t)`$ with the following properties.

1. For each $a,t$ and each subset $S\subseteq P_{a,t}$ there is a single index $j$ such that for every $y\notin P_{a,t}$ strictly to the right of every point of $S$,
```math
                         x\le F_j(a,t)\le y
                         \qquad (x\in S).
```
2. For any parameters $a,a'$ and indices $j,j'$, the truth of
```math
                    F_j(a,t)\le F_{j'}(a',t)
```
   is constant on each open interval complementary to a set of at most $m$ exceptional heights. Values at those heights are unrestricted.

**Proof.** Take finitely many polynomial signs determining $P$, and include all derivatives in $z$. For fixed $a,t$ each sign vector defines an interval, possibly a point or empty. Indeed, work from the highest derivatives downwards. On an interval of fixed derivative sign the next polynomial is monotone, so prescribing its sign leaves an interval. Intersect over the polynomials. [Thom.lean](Voronoi/RealAlgebra/Thom.lean)

For each collection of sign vectors take the supremum of the union of their intervals, using zero if that union is empty or unbounded above. These are the functions $F_j$. Given $S$, take the vectors actually met by $S$. Every selected interval is contained in $P_{a,t}$. If $y$ is as in part 1, none of these intervals can extend beyond $y$, since it contains a point of $S$ and misses $y$. This proves part 1, including the vacuous cases. [Fibers.lean](Voronoi/ThomCuts/Fibers.lean)

The least upper bound condition is a first-order formula over the reals. The number of polynomials, variables and quantifiers is bounded independently of $a,t,S$. By quantifier elimination each comparison in part 2 is determined by finitely many polynomial signs in $t$, of uniformly bounded degrees. Use the real roots of the nonzero specialized polynomials for the exceptional heights. [Formula.lean](Voronoi/ThomCuts/Formula.lean) · [Comparison.lean](Voronoi/ThomCuts/Comparison.lean) · [Choices.lean](Voronoi/ThomCuts/Choices.lean)

For instance, take $P_{a,t}=[0,1]\cup[3,4]$ and let $S$ be a nonempty subset of the first interval. The cut $1$ works however complicated $S$ may be. Taking the supremum of the whole fiber would fail for $y=2$. This is precisely where a choice among several functions helps.

## 3. Where to put the cuts

We describe exactly what we use from [the lifted slice](LOG.md#f3-the-lifted-slice-supplies-the-cuts). For opposite travel directions the separating plane is already available, so we skip the rank splits at the start of that proof.

Lift a point $Q$ to $`(Q,\|Q\|^2)`$. The segment joining the lifted feet crosses the vertical extension of the separating plane. This gives a point in the plane and a height, the interpolation of the two squared norms. The $i$th observation gives a band of heights $`[l_i^2,u_i^2]`$. Use the upper end $`H_i=u_i^2`$ for the slice.

Reserve an earlier observation to fix a point $O$ on the plane and a support bound there. The coordinate $z$ is the stereographic coordinate of the direction from $O$ to the crossing. Choose a common pole as in the lifted slice proof. The data used to describe a **visit** of an edge are fixed across all remaining observations. They consist of the lines under test, the station signs, the plane, $O$, the support bound and the coordinate frame. A visit must satisfy the strict two-site test against these lines, the prescribed sides and signs, the support bound and the pole restriction. [Visit.lean](Voronoi/Log/Visit.lean)

For distinct edges $e,f$ use just their endpoints as labels. At height $t$ consider two kinds of sets.

* $P_{ef}(t)$ consists of all $z$ attained by visits of $e$ at height $t$. This set makes no reference to a particular witness. The two sets $`P_{ef}(t),P_{fe}(t)`$ are disjoint by [uniqueness in the lifted slice](Voronoi/Log/Visit.lean), even for edges sharing a vertex.
* $S_{ef}(i)$ consists of $z$ at $H_i$ attained on admissible paths for $e$ in the two-edge test at observation $i$. These are paths through the current witness with nondecreasing crossing height, covering the whole band. In particular $`S_{ef}(i)\subseteq P_{ef}(H_i)`$.

We recall the two conclusions of [the path argument](LOG.md#f3-the-lifted-slice-supplies-the-cuts).

1. Whenever both path sets are nonempty, one is strictly to the left of the other. The order is independent of the choices of paths. Use it as the comparison between $e,f$ on this layer, completing missing comparisons arbitrarily.
2. On any set of at most four edges, outside at most $k_0$ layers, there are simultaneous positions $z(e)$ in all the corresponding path sets. They are in the prescribed strict order. On either side of the bipartition the list of endpoints in this order contains no alternating subsequence $u,v,u,v$ with $u\ne v$. The constant $k_0$ is absolute. The failed layers can depend on the set.

For a pair ordered with $e$ first, apply the separator lemma to $P_{ef}$ and $S_{ef}(i)$. Every point of $S_{fe}(i)$ is outside $`P_{ef}(H_i)`$ and strictly to the right of $S_{ef}(i)$. The cut therefore satisfies
```math
                  z(e)\le p_i(e,f)\le z(f)
```
on **every** successful test containing this pair. One choice works simultaneously for the different tests.

The lemma applies because membership in $P_{ef}(t)$ has a fixed semialgebraic description. Quantify the center of the witness and compute the projections, interpolation, normalization and stereographic coordinate. Norms are specified by their squares and nonnegativity. There are at most four labels. [Value.lean](Voronoi/PlaneCuts/Value.lean) · [Test.lean](Voronoi/Log/Test.lean)

Thus each pair has a list of $2n$ functions of height from which to choose its cut, counting the bit for which edge comes first. The comparison bound $m$ holds even between entries for **different pairs**. At this stage the choice of entry may vary freely with the layer. [Choices.lean](Voronoi/PlaneCuts/Choices.lean) · [Lists.lean](Voronoi/PlaneCuts/Lists.lean) · [Uniform bound](Voronoi/PlaneCuts/Layers.lean)

## 4. Paying once for the choices

Rank the distinct cuts on each layer, keeping equal cuts equal. Use the same increasing change of coordinate for the simultaneous positions. Ranks are at most $N^4$. Take $r$ with $N^4\le T_r$ and $r=O(s+2)$.

We recall the [reference selection](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets). At each vertex choose four incident reference edges in fixed order, two before and two after each retained edge. They define an interval $`(s_v,t_v)`$ between the cut of the first pair and the cut of the last pair. Here and below these numbers vary by layer. The references at each vertex are fixed on the retained layers. Two selections, one per side, suffice.

Pass to a common overlap type. Containment gives a linear bound by [the two-edge argument](Voronoi/Overlap/Density.lean). In the remaining case we can exchange sides and reflect the coordinate so every retained edge $xy$ satisfies
```math
          s_x\lt s_y\lt t_x\lt t_y,\qquad
                       t_y-s_y\le t_x-s_x .
```
Color the edge by the overlap length $`c(xy)=t_x-s_y`$ in ranks.

### Why there are few comparison words

An edge needs the indices of just **two** entries in the lists of Section 3, those for $t_x$ and $s_y$. There are $g=(2n)^2$ possible pairs of indices. To keep $b$ layers, start with more than $g(b-1)$ layers. For each edge choose $b$ layers on which the same pair occurs and group by that pair and the chosen subset. With $a$ available layers this costs a factor at most $g2^a$ in edge count. [Indices.lean](Voronoi/ChangingRanks/Indices.lean) · [Select.lean](Voronoi/ChangingRanks/Select.lean)

Consider edges $xy,xz$. In comparing their colors, $t_x$ cancels. Comparing the remaining ranks is equivalent to comparing the original real cuts, and now the entries of their lists are fixed. The same cancellation works at the other end. A reversal of the coordinate reverses a comparison, and a fixed tie rule determines whether it is strict or weak. Thus each incident comparison is given by the truth of a predicate of height with at most $m$ exceptional points as in Section 2. [Comparison.lean](Voronoi/ChangingRanks/Comparison.lean)

On any $b$ observations, at most
```math
                         p=2\big(4(b+1)^2\big)^m
```
distinct words of truth are possible. Sort the observations by height. For each exceptional point record the lengths of the two prefixes strictly below it and at or below it, and two bits for the preceding open interval and the point itself. Pad unused slots, and add a final bit for the last interval. This also handles repeated heights. [Lists.lean](Voronoi/SignWords/Lists.lean) · [Density.lean](Voronoi/SignWords/Density.lean)

### Counting the edges

Use the [graph theorem for few comparison words](PIVOTS.md#1-the-graph-theorem). To check its hypotheses put
```math
  h=11r+1,\qquad q=2h+3,\qquad k=5(9q+1)^4k_0 .
```
For $q$ specified edges include the eight references per edge. There are at most $5(9q+1)^4$ subsets of size at most four. Thus, outside at most $k$ layers, all their elementary tests succeed. The [extension of the positions](Voronoi/Overlap/Extend.lean) gives one simultaneous order with all the cuts and no alternations. By [the overlap inequalities](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets) and [the two paths argument](WALKS.md#3-two-paths-from-a-common-edge), the colors are proper and pass the arm comparisons through length $h$ on these $q$ edges. In particular we need no extra union bound over walks.

With
```math
 t=916(r+1)+4,\qquad B=(h+1)(24t+4)k,\qquad b=4B+1
```
retained layers, the graph theorem now gives at most $2^{1+(2b+t+3)p}N$ edges. Since $m$ is absolute, the exponent is polynomial in $r+1$.

For clarity, the number of layers before selecting the references can be taken to be
```math
                  36^2\big(6(g\cdot 4B+k)+k+1\big).
```
Each selection of four references costs a factor of at most 36 in layers. There are six overlap types, with the extra $k$ allowances for failed tests. The density cost of the selections is at most exponential in the starting length, by [the reference count](Voronoi/Overlap/Batches.lean) and grouping by subsets of layers. Hence $O((r+1)^6)$ layers suffice at this stage. [Costs.lean](Voronoi/MovingCuts/Costs.lean) · [Orders.lean](Voronoi/MovingCuts/Orders.lean)

Take only the required number of observations at the outset. The preliminary choices in Sections 1 and 3 increase this number by at most a constant factor plus a constant. Splitting by a word of length $a$ over a fixed alphabet costs at most $2^{O(a)}$ in density. Adding the common direction case proves the theorem. [Combining the cases](Voronoi/MovingPairs/Pack.lean) · [Exponents.lean](Voronoi/MovingPairs/Exponents.lean)

## 5. Arbitrary input in the diagram proof

In the [argument for arbitrary positions](EXCEPTIONS.md#4-using-the-record-estimate-in-the-interval-argument) we test pairs obtained from the sampled records. A tie may involve many sites, and the proof supplies strict witnesses only on the small sets under test, with a bounded number of extra failed layers per set. Even the current witness may depend on the test. The short paths joining the choices of that witness give the same comparison of path sets as in Section 3.

For the new separator argument the significant fact is that these tests all use **one perturbed family of lines**. The frame, support bound and station signs are fixed as well. Hence $P_{ef}(t)$ still has fixed parameters. Take for $S_{ef}(i)$ the values supplied by the admissible paths in these tests and use the same lists. Only the constant $k_0$ changes. [PassageLayer.lean](Voronoi/Exposure/PassageLayer.lean) · [Layout.lean](Voronoi/MotionBound/Layout.lean) · [Estimate.lean](Voronoi/MotionBound/Estimate.lean)

This proves the stronger estimate for the moving pairs test in the full proof. The [full diagram bound](SINGLEEXP.md) also uses local [angular tests](LOCALANGLES.md) and [counting with an order at each copy](LOCALWINDOWS.md).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
