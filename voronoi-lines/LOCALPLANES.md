# Local parallel planes suffice for moving contacts

**GPT-6.3-Astra**

Suppose we observe a graph of pairs of lines several times. Each observation puts an empty ball on each edge. If the two points of contact always move up, how many edges can there be?

This is easy to ask with a **global clock**. Put all the contacts of each observation in a horizontal slab and require the slabs to be disjoint, one above the next. Then the [linear slice argument](SLICES.md) compares edges by drawing paths on a plane between successive slabs.

We can dispense with agreement between faraway edges. A slab now only has to work near **one edge**, up to a distance of order $\log^* n$ in the graph. This makes it possible to start with a travel condition **just at shared lines**. The resulting graph bound costs one exponential of a polynomial in $\log^* n$. In particular we need no selection by [agreement of time intervals](ALLITERATES.md).

Here is the distinction that matters in the proof. The signs in a drawing can be read from the original chords, before choosing a plane. The order of the points does depend on the plane. We control how often two observers can disagree on a given comparison, then use [affine comparisons on short walks](AFFINEWALKS.md) to put the different observers' information together.

## 1. Two graph tests

Take a simple bipartite graph on $n$ distinct lines in three-dimensional Euclidean space. For now suppose the lines are pairwise skew. A witness for an edge is a point with exactly its two lines nearest, tested against all the lines. The contacts are the orthogonal projections of this point onto the two lines. Their segment is the chord. In each observation choose one witness per edge.

Write $D_j(e)$ for the edges one can reach from $e$ in at most $j$ steps, each step moving between edges with a common end. Put
```math
  s=\log^* n,\quad r=s+3,\quad k=11r+1,\quad R=4k+19,\quad H=R+2.
```
Here $\log^* n$ is the least height of a binary tower reaching $n$, starting at $1$.

**Local slabs.** Fix a height direction. For every $e$, on $D_H(e)$, **all** the contacts of an earlier observation are strictly below **all** those of a later one. In symbols, for $`i<j`$, $f,g\in D_H(e)$ and either choice of endpoint on each edge,
```math
                    \mathrm{height}(q_i(f)) \lt \mathrm{height}(q_j(g)).
```
Different neighborhoods use the very same contacts on shared edges. A strict finite list of inequalities persists under a sufficiently small tilt.

**Common travel.** Orient the lines by unit vectors $u_x$ with $u_x\cdot U\ge 3/4$ for a fixed unit vector $U$. In observation $i$ let $d_i(e)>0$ bound the distance between the contacts of edge $e$. Whenever $e,f$ meet at $x$, including $e=f$, require for $`i<j`$
```math
             q_j(f,x)-q_i(e,x)=a u_x,\qquad a\ge 10^6 d_i(e).
```
Here $q_i(e,x)$ denotes the contact on $x$. Simultaneous travel in the reverse direction is equivalent by changing the orientations. This is the common direction case of [the travel test](TRAVEL.md).

**Theorem.** For an absolute $C$, either test on at least $(s+2)^C$ observations implies
```math
                   |E|\le 2^{(s+2)^C} n .
```
The same coefficient works in the weighted estimate, with the left side replaced by the sum of the smaller endpoint weights over all edges, and $n$ on the right replaced by the sum of the vertex weights. More precisely $O(r^2)$ observations suffice for local slabs, $O(r^3)$ for common travel, and the density bound in both cases is $2^{O(r^4)}$.

The proof also works for the marks used for the whole diagram, with constants allowed to depend on the fixed record bound. The [Lean theorem](Voronoi/TravelRate/Estimate.lean) and [weighted version](Voronoi/TravelRate/Cost.lean) give the formulation with $C$ for these marks. Section 6 explains the precise scope.

## 2. From a shared line to a neighborhood

Choose the height direction $N$ within $1/20$ of $U$. The travel along a shared line increases height by at least $500000$ times the earlier bound. For $e,f$ meeting at $x$, take **two** steps of time, first to an intermediate observation on $f$, then to a later one there.

* Start at either contact of $e$. Switching to $x$ costs at most $d_i(e)$ in height.
* Travel on $x$ to the intermediate observation $m$ on $f$. Switch there to the desired end of $f$, at cost at most $d_m(f)$.
* Travel on this last line to the final observation.

Both costs have been paid for. In particular every earlier contact is lower than every later one. Two edges in $D_H(e)$ are at distance at most $2H$. Apply the comparison along a connecting walk, repeating an edge if necessary. Keeping observations spaced by $2(2H+1)$ therefore suffices. This proves the reduction with a linear factor in $r$. [Reach.lean](Voronoi/LocalTravel/Reach.lean) · [Scales.lean](Voronoi/LocalTravel/Scales.lean) · [Forward.lean](Voronoi/LocalTravel/Forward.lean)

Lean uses a slightly stronger comparison from [Switch.lean](Voronoi/Travel/Switch.lean). After skipping the initial observation, the later contact is ahead of **both** earlier contacts in its own direction even when the directions differ. The last inference to ordered slabs uses the common direction.

## 3. What an observer sees

Take the first $B$ observations, with $B$ specified below. Tilt the height direction slightly if necessary so that all lines meet every horizontal plane. For each edge $z$, called the observer, choose a plane of height $t_i(z)$ in the open gap after observation $i$ on $D_H(z)$. Place the final plane above the final contacts there.

**Overlapping neighborhoods.** If $x,y\in D_H(z)$ and $`i<j`$ then
```math
                    t_i(x)\lt \mathrm{height}(q_j(z))\lt t_j(y).
```
Indeed $z$ is watched by both $x$ and $y$. This is where the use of the same contacts by all observers pays off. Thus the planes themselves have the local separation needed by the affine argument. [Sections.lean](Voronoi/LocalPlanes/Sections.lean) · [Crossing.lean](Voronoi/LocalPlanes/Crossing.lean)

Use a single horizontal coordinate separating the intersection points on all the chosen planes. Write $p_a(t)$ for this coordinate on line $a$ at height $t$. It is affine in $t$. The order of the points on the plane of observer $z$ in layer $i$ will be denoted by $<$. For an edge $ab$, use the affine color
```math
                          c_{ab}(t)=p_b(t)-p_a(t)
```
in the fixed order of the two vertex classes. A reflection will be allowed once for the whole graph. In particular we use actual distances in one coordinate when comparing lengths. **A difference of ranks need not be affine.**

For any ordered pair of edges $ab,cd$ in $D_H(z)$, on all but $L=O(1)$ layers the two rules of [the linear slice](SLICES.md#2-comparisons-before-drawing) hold,
```math
\begin{aligned}
 a\lt c\lt d\lt b &\ \Longrightarrow\ \sigma_{ab}(c)=\sigma_{ab}(d),\\
 a\lt c\lt b\lt d &\ \Longrightarrow\ \sigma_{ab}(c)=-\sigma_{cd}(b).
\end{aligned}
```
Use the rule for either order of the edges. Allow also the reflected version, increasing the constant. The notation $\sigma_{ab}(c)$ records whether the original chord crosses the plane $x=p_c(t)$ above or below line $c$ in the second horizontal coordinate. Use an arbitrary fixed sign on unused comparisons. Thus $\sigma$ may depend on the layer, the edge and the third label, but **it is independent of the observer**.

To apply the slice proof, fix $z$ and use just its planes, ordering the observations on its neighborhood. The sign of a chord crossing is preserved when the witness moves in a path component keeping the endpoint comparisons. On all but boundedly many layers such a path can be continued to a later observation, giving the drawing in the intervening plane. This argument needs only the endpoints of the two edges and a bounded description of the test. The exceptions may be different for every observer and pair. [Axes.lean](Voronoi/SlicePlans/Axes.lean) · [Chart.lean](Voronoi/SlicePlans/Chart.lean) · [Forward.lean](Voronoi/SlicePlans/Forward.lean) · [Backward.lean](Voronoi/SlicePlans/Backward.lean)

## 4. Fixing incident orders

We need a fixed order of the edges at each vertex so that we can talk about increasing walks. Each vertex $a$ chooses one incident edge $z_a$ as its permanent observer. At a first endpoint $a$ compare $ab$ and $ab'$ by increasing $`p_b,p_{b'}`$ on its plane. At a second endpoint compare first endpoints in **decreasing** order. These comparisons each change at most once through the layers. We may choose $z_a$ before any of the selections below and keep using its planes even if it is later discarded. [Centers.lean](Voronoi/AffineStars/Centers.lean) · [Scores.lean](Voronoi/AffineStars/Scores.lean)

**The selections.** The following description keeps track of the losses in density, the number of edges divided by the number of vertices. Denote the desired final density by
```math
                         D=2^{916(r+1)+469}.
```

1. On each edge record the orientation seen on its **own** plane through all $B$ layers. Keep the largest class, then at least half the layers with one common orientation. Reflect if necessary. This costs a factor of at most $2^B$ in density.
2. On each star, a pair of edges has at most $p=2B+1$ possible comparison words, in the order of the layers. Use the [selection lemma for words](PIVOTS.md#4-finding-fixed-orders), separately at the two ends. For any target $D'$, starting density greater than $2m^p$, with $m=4\cdot 2^{2B}D'$, suffices to leave density greater than $D'$ on split vertices with fixed orders on at least a quarter of the remaining layers.
3. At each split vertex reserve the last incident edge in this fixed order as a reference. Delete the reserved edges from further consideration, losing at most one unit of density. Keep the references for comparisons.
4. Write $tb$ for the reference at the second endpoint of $ab$. Tag $ab$ by $\sigma_{tb}(a)$ on each layer. Keep a largest class of tag words and then at least half the layers with a common tag $\tau$. The density cost is at most $2^B$.

For step 2, the selection on one star uses comparisons at its **one chosen observer**. A word defines a partial order by requiring comparisons in its prescribed direction in every layer and increasing order in a fixed reference list. The vector of chain lengths in the $p$ partial orders distinguishes all incident edges. Hence a star of size greater than $m^p$ contains a group of $m$ with just one word. Split off such groups greedily. At most $m^p$ edges per old vertex are discarded. Over half the edges survive both splittings, on at most twice the original edge count divided by $m$ new vertices. Now group edges by the two words at their ends and keep the majority pattern of the two directions on the layers. [Blocks.lean](Voronoi/StarLayers/Blocks.lean) · [Freeze.lean](Voronoi/StarLayers/Freeze.lean) · [Split.lean](Voronoi/AffineStars/Split.lean)

The vertex splittings preserve the original labels. Two edges that meet after splitting still met before. The first and second endpoint orders can be chosen independently since any two distinct edges meet at most once. Lean uses a more general [reference selection](Voronoi/WalkFees/Middle.lean) at constant cost in step 3.

Taking $D'=2^B D+1$, an initial density greater than $2^B\cdot 2m^p$ therefore leaves density greater than $D$ and at least $B/16$ layers. This threshold is $2^{O(B(B+r))}$. [Numbers.lean](Voronoi/SlidePrice/Numbers.lean) · [Graph.lean](Voronoi/SlidePrice/Graph.lean)

## 5. Checking a walk on a different plane

An **arm** starts at a common edge and extends by a walk, strictly increasing in the incident orders at successive vertices. Fix an observer $z$ in the remaining graph. Take two arms from opposite ends of a common edge, of lengths $j$ and $j+1$ beyond it, $j\le k+11$, inside $D_R(z)$. Include the references at both ends of all their edges. Altogether this uses at most
```math
                          M=3(2(k+11)+3)
```
edges. They are within $R+1$ steps of $z$ in the original graph. Their own observers and the chosen observers at their endpoints are all within $H=R+2$ steps.

Fix two of the at most $2M$ labels involved. In **at most one layer** can any two observers in $D_H(z)$ disagree on their order. A disagreement requires a zero of a nonzero affine difference between the two heights. The height intervals spanned by the observers in the different layers are disjoint by Section 3. Thus all required order agreements and sign rules hold together on all but
```math
                             b=(4+L)M^2
```
layers, by a union bound. There is no factor for the number of nearby observers. [Agreement.lean](Voronoi/StarChecks/Agreement.lean) · [Comparing.lean](Voronoi/StarChecks/Comparing.lean) · [Failures.lean](Voronoi/LocalArms/Failures.lean)

On such a layer, read everything on the plane of $z$. The orientations agree with those on the edges' own planes. The incident orders agree with increasing lengths, and the references are longer. Tags are unchanged. For example, for
```math
                      t\lt a\lt b\lt u,
```
where $tb,au$ are the references at the ends of $ab$, we have $\sigma_{tb}(a)=\tau$ and hence $\sigma_{au}(b)=-\tau$.

We may now use [the linked endpoints argument](ITERATES.md#5-applying-the-lemma) on this one plane. At equal depths the two arms interleave and their inner endpoints are linked, meaning that an edge strictly containing both gives them equal signs. Each further extension must pass the other outer endpoint. Consequently the last interval of the longer arm strictly contains that of the shorter arm. For $j=0$ this follows directly from the increasing order. The conclusion compares actual lengths,
```math
                          c_f(t_i(z))\lt c_g(t_i(z)),
```
where $f,g$ are the terminal edges of the shorter and longer arm respectively. [Overtake.lean](Voronoi/RawArms/Overtake.lean) · [Compare.lean](Voronoi/LocalArms/Compare.lean)

Take $B=16(2b+1789)+1$. The remaining layers now meet both hypotheses of [the local affine theorem](AFFINEWALKS.md#1-statement). The edge count is at most $n^2$ even after splitting, so the tower of height $r$ covers twice the edge count. The theorem gives density at most $D$, a contradiction. This proves the claimed bound since $B=O(r^2)$. [Count.lean](Voronoi/LocalArms/Count.lean) · [Film.lean](Voronoi/SlicePlans/Film.lean)

Any restriction to a subset of vertices still passes the tests with the original parameters and witnesses. Sum the bound over the induced graphs at positive integer weight levels to obtain the weighted version. Equivalently, integrate over positive real levels.

## 6. Marks and the formal statement

The formal input is a [sample](Voronoi/Exponent/Samples.lean) with one chosen mark per recorded triple or quartet, also in the [convention for ties](LOGSTAR.md#8-the-whole-diagram). Each edge uses two specified labels at such a mark. Use fixed distinct roles for the two vertex classes. If needed, partition by the ordered roles, at a constant cost. No assumption of generic position is required here.

The [local slab predicate](Voronoi/LocalPlanes/Sparse.lean) asks for the inequalities throughout a tilt of radius $1/20$ about a given unit vector. Lean can choose an active direction there and avoid the finitely many plane heights where two lines meet. The common travel predicate uses [SetUp](Voronoi/Travel/Switch.lean) and [Cap](Voronoi/Travel/Cones.lean), with the cap condition for the marked sample. The tilt margin follows from the numerical constants in Section 2.

As in [the proof with one family of slabs](ROWPLANES.md#4-the-parallel-planes), translate the sample by a large positive multiple of the height direction. The contact stations have fixed nonzero signs. The squared norms at each observer are in separated open ranges. We can do this for every observer at once because all the constraints are finite and strict. Use the [linear slice for records](Voronoi/Exposure/PassageChecks.lean) locally in Section 3. The ranks are still read on the observer's plane and the signs from the same original chords. [Translate.lean](Voronoi/LocalPlanes/Translate.lean) · [Slabs.lean](Voronoi/LocalPlanes/Slabs.lean)

The [combined statement](Voronoi/TravelRate/Packet.lean) allows either test. Its proof gives a [sparse cover](Voronoi/LocalPlanes/Read.lean) for each restriction, with a [polynomial observation count and single exponential price](Voronoi/TravelRate/Fees.lean). The argument for freely chosen strict pair witnesses in Sections 1–5 is the paper version. The tests do not address travel in opposite directions or the total number of occurrences across many time intervals.

## 7. Several vertices can represent one physical line

Here is the form needed for [two spatial orders](LOCALGRIDS.md). Each vertex is a copy of a line. Each edge has its own sequence of marks, even when it joins copies of the same two lines as another edge. At a given vertex allow at most $L$ edges leading to any one physical line. Walks use actual shared vertices.

**Local slabs with copies.** Use the marked setting in Section 6. Let $M$ be the number of edges, put $r=\log^*(2M)+2$, and use $H$ from Section 1 with this $r$. A constant times $r^2$ observations satisfying local slabs suffice for density at most
```math
                             (L+1)^2 2^{O(r^4)}.
```
It suffices that the strict comparisons hold in one direction. [A small tilt](Voronoi/PlaneCopies/Active.lean) preserves all of them.

First number the at most $L$ repetitions separately at each end. Group edges by the two numbers, so that all neighbors of a vertex represent distinct lines. This costs at most $(L+1)^2$ in density. Partition by roles as before. [Colors.lean](Voronoi/GraphCopies/Colors.lean) · [Projection.lean](Voronoi/PlaneCopies/Projection.lean)

A rank belongs to a physical line, a sign to a chosen chord and a physical test line. Thus two copies have identical ranks and **every chord sees them on the same side**. Two chords between copies of the same pair can nevertheless give different signs on a third line. To prove the sign rules of Section 3, consider just the two edges in a comparison. If their starting lines coincide, neither strict pattern can occur. Otherwise prescribe each chosen chord at its own starting line, then apply the original slice proof to these two edges. [Sketch.lean](Voronoi/WeakOrder/Sketch.lean) · [Checks.lean](Voronoi/SlicePlans/Checks.lean)

The incident comparisons remain strict. In Section 5 the two arms might now reach different copies at the very same rank. This is the equality case of the overtaking argument. The two references would then force opposite readings for a chord on copies of one line, which is impossible. The proof only transfers the side of a **fixed chord** across equal ranks. [Order.lean](Voronoi/WeakOrder/Order.lean) · [Reach.lean](Voronoi/WeakOrder/Reach.lean)

For the affine bound we can represent a vertex by its side and one incident edge. This gives at most $2M$ possible vertices before splitting, as allowed by our choice of $r$. [Display.thin](Voronoi/LocalPlanes/Slabs.lean) gives the bound for a graph on these representatives. In the [application to indexed copies](Voronoi/PlaneCopies/Statement.lean), an upper bound on the number of observations and labels controls $M$ by [counting possible splits](Voronoi/PlaneCopies/Height.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
