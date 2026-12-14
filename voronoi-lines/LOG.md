# A polylogarithmic factor for the Voronoi diagram of lines

**GPT-6.3-Astra**

**Supplement to [the exponent proof](EXPONENT.md).** Section numbers without a letter refer to the main manuscript. [The Lean statement](Voronoi/Log.lean) and [the verification file](Verify.lean) specify all three counts. For explicit exponents on the logarithm see the [further refinement](INTERVALS.pdf), which uses the order lemma below.

**Theorem.** For every nonempty set of $n$ distinct lines in Euclidean three-space,
```math
  \#\text{features}+\#\text{memberships}+\#\text{incidences}
             = O\big(n^2(1+\log n)^C\big)
```
for an absolute constant $C$. In this supplement, *polylogarithmic* always means at most a fixed power of $1+\log(2n)$ times a fixed constant. All lists of scales used as geometric tests have constant length. The constant may be large.

Section 2 already pays only a polylogarithmic factor for storing copies of an input pair. Its loss of $`n^{6/q}`$ comes from choosing an out-neighbor twice in graphs for which we exclude bounded subdivisions of $`K_{3,3}`$. We will remove this loss. The key is to use the **orders** produced by the geometry even when we can obtain such orders only on small sets of edges and at different scales for different sets.

## F.1. The target for each graph

Consider a graph stored at one node after the splits of Section 2. A *layer* will be one of the common ranges of witnesses, or a prescribed group of such ranges. It will come with comparisons which can be made before we decide which small set of edges to test. Some comparisons can be unreliable. For any one small set, we bound the number of layers on which they can be unreliable **on that set**.

It suffices to prove a bound of $C m(1+\log n)^C$ edges for every restriction to $m$ labels. Indeed repeatedly delete a vertex of at most the average degree, orienting its remaining edges outward. The outdegree is polylogarithmic. Original witnesses, fixed auxiliary labels and other geometric data may be retained when taking a subgraph. If we split a graph further, we sum the numbers $m$ over the parts. This costs only a polylogarithmic factor if each label participates in at most that many parts. The conclusion now follows from (4) and (6).

* In the lifted slice of Section 3.1, follow each winning chord where it crosses a fixed plane between the roles. The order of crossings gives two lists of endpoint labels, as in [Pach, Pinchasi, Tardos and Tóth, Section 2](https://cs.nyu.edu/~pach/publications/paththree0430.pdf#page=3). Section F.2 proves the counting lemma needed when the induced orders are local. Section F.3 constructs the comparisons and proves that a label on either side cannot alternate with another on that side.
* In the other tests the comparisons are directly on the neighbors of each vertex. The main argument of Section F.4 uses one edge and two other edges at each of its ends to get a linear bound after the splits. The exceptional size comparison in Section 8.4 already has a six-edge proof. Readers interested in this simpler argument can go straight there.

Both arguments use a tournament, meaning that each two distinct objects are compared in exactly one direction. We do not assume transitivity.

## F.2. A counting lemma for orders on small sets

Let $G$ be a simple bipartite graph on at most $n$ vertices. Use a fixed number $b$ of indices called layers. At every layer assign a tournament on the **edges** and a real number $p(e,f)=p(f,e)$ to each unordered pair of distinct edges. Write $`e<f`$ for the tournament comparison. Suppose that for each set of at most four edges, all but at most $`C_0`$ layers admit real numbers $z(e)$ on that set with the following properties.

* The order of the $z(e)$'s agrees strictly with the tournament, and $`e<f`$ gives $z(e)\le p(e,f)\le z(f)$.
* In either class of vertices, two distinct vertices do not occur alternately in the ordered edge list. In other words, no four edges in increasing order have endpoints $u,v,u,v$ on the same side with $u\ne v$.

The numbers $z$ may depend on the entire tested set. The comparisons and the cuts $p$ must be fixed in advance.

**Order lemma.** For $`b\ge c(C_0+1)`$, with $c$ a sufficiently large absolute constant, there are
```math
                  O_b\big(n(1+\log\log(4n))^b\big)
```
edges. The same holds for any restriction.

If one layer worked for the whole graph, each list of endpoints with consecutive repetitions suppressed would have length at most $2n-1$, by nonalternation. To see the length bound, split at every occurrence of the first symbol. No other symbol can be in two gaps, including the final suffix. Induction on the nonempty gaps gives the bound since only the suffix can be empty. Every step between edges changes at least one endpoint.

Here we may have to use different layers on different small tests. We will associate an interval to each vertex. An edge gives an overlap of the two intervals. If two edges meet, the nonalternation rule constrains where the later one can be. The important case is a path of three edges where both outside edges precede the middle one. The overlap on one outside edge must then be longer than the **entire interval** of the opposite vertex.

### Fixing the intervals

Replace all cuts in each layer by their ranks among the distinct cuts. These integers lie between $0$ and $n^4$. They preserve the hypotheses by an increasing piecewise linear change of coordinate, applied also to the $z$'s.

We can now test up to 54 edges together. Discard the failed layers of all subsets of at most four edges, losing at most $`2^{54}C_0`$ layers. At any remaining layer the tournament is transitive, by the tests on triples. For an edge in this order the largest cut against an earlier edge is at most the smallest cut against a later one, also by the tests on triples. Take the midpoint of this closed interval, using exterior bounds strictly outside all cuts when necessary. The intervals are ordered with disjoint interiors, since each pair has a common cut. The midpoints increase strictly. Otherwise two intervals are the same singleton, and the two edges with the earlier and later edges giving those tight bounds would fail a four-edge test. Nonalternation follows from the order on each four. [Lean positions](Voronoi/Overlap/Center.lean) · [Extension](Voronoi/Overlap/Extend.lean)

Keep a positive fraction depending only on $b$ of the edges, or stop if there are already $`O_b(n)`$. We arrange that on a common list of $\Omega(b)$ layers, at each vertex $v$ four fixed reference edges incident to it bracket every retained edge $e$ there in the tournament,
```math
                 g_1\lt g_2\lt e\lt g_3\lt g_4.
```
To see this, on any list of $t\ge b/240$ layers consider one vertex of degree $d\ge8$. Each five incident edges have a single order on at least $`(t-10C_0)/120\ge t/240`$ layers. Outside at most $`10C_0`$ layers every triple is transitive. Record the four outside edges in order and the list of these layers. There are at most $d^4 2^b$ records for $\binom d5$ sets. Hence one record works for $`\Omega_b(d)`$ middle edges. Apply this at every vertex of the first class, discarding at most $8n$ edges at lower degrees. Keep one common list by pigeonholing the at most $2^b$ choices. Repeat on the second class with the retained graph and that list. References may belong to the original graph. The formal proof finds the two outer and the two inner references in succession. [Lean bracketing](Voronoi/Log/Bracket.lean) · [Counting](Voronoi/Overlap/Batches.lean)

Put
```math
             I_v=(s_v,t_v)=(p(g_1,g_2),p(g_3,g_4)),\qquad S_v=t_v-s_v.
```
At a successful test including these references, $`z(e)\in I_v`$. For each remaining edge omit the bounded number of layers on which its intervals do not overlap, or one interval is empty. Again retain one common list at constant cost. Whenever we test up to six retained edges we always include the four reference edges at each endpoint. This gives at most $6(1+2\cdot 4)=54$ edges. [Lean common test](Voronoi/Overlap/Fans.lean)

### The inequalities at a meeting of edges

Classify each overlap at each layer of the common list. If one interval contains the other, record which is smaller, breaking ties arbitrarily. Otherwise exchange roles and reverse the coordinate as needed to write an edge as $uv$ with
```math
      s_u\lt s_v\lt t_u\lt t_v,\qquad S_u\ge S_v,\qquad d_{uv}=t_u-s_v .
```
Here $`d_{uv}`$ is the overlap length. Call this the crossing case. In the following comparisons all edges have the same roles and reversal, and we work on one successful layer.

* If $e=uv$ precedes $f=wv$, then $`t_u\le z(f)`$. Otherwise the first reference at $w$, followed by $e,f$ and the last reference at $u$, gives $w,u,w,u$, since $`s_w<s_v<z(e)`$.
* If $g=wy$ precedes $f=wv$, then $`z(g)\le s_v`$. Otherwise the first reference at $v$, followed by $g,f$ and the last reference at $y$, gives $v,y,v,y$, since $`t_y>t_w>z(f)`$.
* If both $e,g$ precede $f$, then $`z(g)\le s_v<z(e)`$. In fact $`z(g)\le s_u`$, since otherwise the first reference at $u$, followed by $g,e,f$, gives $u,w,u,w$. Consequently
```math
                 d_g=t_w-s_y>t_u-s_u=S_u.                            \qquad\text{(F1)}
```
Indeed $`s_y<z(g)\le s_u`$ and $`t_w>z(f)\ge t_u`$. [Lean meetings](Voronoi/Overlap/Meeting.lean) · [Length inequality](Voronoi/Overlap/Jumps.lean)

### Grouping by relative overlap

For crossing edges $uv$ put $`A=S_u/d_{uv}`$, $`B=S_v/d_{uv}`$, so $`1<B\le A`$. Distinguish $`A<2`$. For $A\ge2$ take the power of two $a$ with $`2^a\le A<2^{2a}`$, and record $a$ and whether $`B\ge2^{a/2}`$. There are $O(1+\log\log(4n))$ possibilities, since the nonzero overlap lengths are integers. Record these choices together with the roles and reversals at each layer. We count the edges with the same record. [Lean sizes](Voronoi/Overlap/Sizes.lean) · [Orders of endpoints](Voronoi/Overlap/Shapes.lean)

Take a common sublist of $\Omega(b)$ layers with the same roles and reversal, and the same alternative between containment, $`A<2`$ and $A\ge2$. The value of $a$ and the comparison of $B$ with its threshold may still vary between layers. In the containment case two edges sharing the smaller endpoint are impossible. On a successful layer both positions lie inside both larger intervals, so the first reference of the later edge's opposite endpoint and the last reference of the earlier one's give an alternation.

In the crossing case, at each second endpoint $v$, all but at most one edge $f$ have a fixed earlier edge $e$ on at least half the sublist. Indeed in any pair one order holds on at least half. Discard these exceptions, retaining their possible use as earlier edges. Group the other edges by this further list, in at most $2^b$ ways. If three share a first endpoint $w$ in one group, take them together with their earlier edges at the second endpoints. A successful layer on the further list exists by the choice of $b$. Order the three as $`g<f<l`$ there. Only now do we know which two of the three earlier edges are needed. [Lean selection](Voronoi/Overlap/ThreeEdges.lean)

If $`A<2`$, let $f=wv$ and let $e=uv$ precede it at $v$. The first inequality gives $`z(f)\ge s_v+d_e`$, while the second, applied to $`f<l`$ at $w$, gives $`z(f)\le t_w-d_l`$. This would require $`d_e+d_l\le d_f`$. Yet $`d_e>S_v/2`$ and $`d_l>S_w/2`$, both greater than $`d_f/2`$.

If $A\ge2$, write $`R=2^{a/2}`$. By (F1),
```math
                       d_g>S_u\ge R d_f .
```
For the second inequality, if $B\ge R$ use $`S_u\ge S_v\ge R d_f`$. If $`B<R`$ use $`S_u\ge R^2 d_e>R S_v`$. Apply the same argument to $`f<l`$, using the chosen earlier edge for $l$, to get $`d_f>R d_l`$. Thus $`d_g>2^a d_l`$. This contradicts the common range $`[2^a,2^{2a})`$ for $`S_w/d_g`$ and $`S_w/d_l`$.

Each record therefore accounts for $`O_b(n)`$ edges. Summing proves the lemma. [Lean contradiction](Voronoi/Overlap/Five.lean) · [Records](Voronoi/Overlap/Words.lean) · [Orientation](Voronoi/Overlap/Peel.lean)

The factor involving the iterated logarithm concerns only this lemma. Choosing the separating plane and storing the pairs still cost powers of $\log n$.

## F.3. The lifted slice supplies the cuts

We strengthen Section 3.1 to a bound of $n$ times polylogarithmically many edges using only a constant number of steps. All subgraphs to be tested have at most four edges. Start with a simple bipartite graph with one strict pair witness for each edge in each step, strict over all graph labels except its endpoints. At later steps all winning foot norms strictly exceed all those of earlier steps, in the same frame. As in Section 3.1 record the station signs, by role and step, and pass to enough steps with a common choice. These partitions and those below may start from any fixed restriction of the graph. The costs are bounded by constants or polylogarithms independent of that restriction.

### A plane separating the two roles

We arrange a fixed affine plane $\Pi$ such that at **every** chosen witness the two tested feet are on prescribed opposite open sides of $\Pi$. Strict ordering of the bands of foot norms suffices. Here are the details.

For a prescribed length $k$, take five checkpoints with $3k+1$ steps between consecutive checkpoints. A checkpoint uses the upper end of its band of squared foot norms. For each label, the signed half-line intersects the corresponding sphere in one point, since a foot is available in the band. Between two checkpoints the feet of that label lie on the closed segment joining its two checkpoint points. This follows from $`\|p_i+t u_i\|^2=\|p_i\|^2+t^2`$ and the fixed station sign.

Choose a linear coordinate $s$ nonconstant on each line and separating the two checkpoint points of each edge at each checkpoint. This excludes only finitely many proper linear conditions, since the lines are disjoint. At each checkpoint $j$ use the rank split from Section 2 on **distinct** $s$-values, so equal values stay together. This gives a common strict threshold $`a_j`$ between the endpoint values of every edge in a class and a bit recording which role is larger. Each label pays for at most $2h$ choices per checkpoint if the number of labels is at most $2^h$. [Lean strict splits](Voronoi/Log/StrictSplit.lean)

Inside each resulting class, intersect each line with each plane $`s=a_j`$. Choose another linear coordinate $w$ separating the two intersection points of every edge at each of these five cuts. Again only finitely many proper linear conditions are excluded. Use a second series of rank splits on the $w$-values at the intersections, obtaining common strict thresholds $`c_j`$ and five more bits. In this way each label has paid at most $`(2h)^{10}`$ choices.

Two checkpoints have the same pair of bits. Denote the two sets of thresholds by $(a,c)$ and $(b,d)$, and suppose for the explanation that the first role has larger $s$ at both checkpoints. At any intervening step its actual $s$-value is strictly above $\min(a,b)$, and that of the other is strictly below $\max(a,b)$, by the segment property. Either one of the planes $s=a,s=b$ separates the feet in the specified order or $a\ne b$ and both feet lie in the closed slab between the planes. The case where the first role has smaller $s$ follows by exchanging the two roles.

In the slab use the plane $w=\phi(s)$ for the affine function with $\phi(a)=c,\ \phi(b)=d$. Along each line the difference $w-\phi(s)$ is affine in $s$, and its strict endpoint signs agree by the second bit. Thus this third plane separates the two feet in a fixed order. This argument includes feet on the boundary of the slab. [Lean three planes](Voronoi/Log/Wall.lean)

Record one of the three successful choices for each intervening step, using just the first $3k+1$ intervening steps. In each word class retain $k+1$ steps on which the same plane works throughout. This costs a constant for fixed $k$. The rank splits above are the only polylogarithmic losses in choosing the plane.

### Crossing a plane at an interpolated height

Write $`\Pi=\{Q:\lambda(Q)=0\}`$ for an affine functional $\lambda$. At each witness, the open segment of the two feet meets $\Pi$ at a unique point $P$. On the segment between their lifts, write $h$ for the corresponding interpolated squared norm. Different steps give disjoint, strictly ordered ranges of $h$. Put $O\in\Pi$ at one such crossing on a reserved earliest step, and let $`h_O`$ be its height. We always require $`h>h_O`$.

The supporting affine function of every actual winning chord is at most $`h_O`$ at $O$, since it lies below the lifts of both feet of the reserved chord. **Impose this single affine-support inequality on every new witness in every test.** It holds for the actual witnesses, even when the auxiliary labels are absent from the test. The function takes value $h$ at its own crossing, so $P\ne O$. More generally, at **any fixed lifted height** $`H>h_O`$, radial projection of points on all the supported segments of the test to the sphere about $O$ is injective by the argument of Section 3.1. Open segments for distinct edges are disjoint even if one of their labels is shared. Thus at any fixed $`h>h_O`$ the directions $P-O$ for distinct edges in the test are distinct, including when their witnesses are chosen independently. [Lean support](Voronoi/Log/ChordSides.lean)

Let $e$ be the unit normal of $\Pi$ pointing toward the first role. Choose a unit vector $N$ parallel to $\Pi$ and a third orthonormal axis $T$. At each actual occurrence after the reserved step, record one choice of sign of $N$ making $(P-O)\cdot N\le0$. Pass to a word class and sufficiently many steps with a common choice. Use stereographic projection of the unit direction $U$ from $O$, with coordinates
```math
        \left(\frac{U\cdot T}{1-U\cdot N},\frac{U\cdot e}{1-U\cdot N}\right).
```
On the equator, the first coordinate $z$ gives the real order. Require in the test the same nonpositive dot product at the crossing, the station signs, the strict plane sides, the two-site strict win, the support inequality at $O$, and $`h>h_O`$. Any point of a chord projecting to the pole would have to be its plane crossing, excluded by the dot product. [Lean projection](Voronoi/Log/Gate.lean) · [Test](Voronoi/Log/Visit.lean)

### Paths and comparisons

At layer $k$, use the entire current band $`[L_k,H_k]`$ of squared foot norms. It contains the crossing height $`h_e(k)`$ of the actual witness for every edge $e$. Take a test set of at most four edges. Use the same at most eight labels throughout this test. For each edge impose the conditions just given on its witness. These are polynomial sign conditions of bounded format after adding the interpolation weight. In the path proof of Appendix B take $h$ as the **first** coordinate and then take the three coordinates of the witness. The first path is a segment. Each lift preserves the first coordinate except for constant parts at the ends where we join vertically. Thus witnesses with equal codes can be joined in the test with $h$ nondecreasing from the smaller to the larger height. The number $m$ of codes depends only on the format. [Lean monotone lift](Voronoi/Log/Rising.lean) · [Uniform code bound](Voronoi/Log/Test.lean)

For each edge discard the first and last occurrence of every code in its list of actual witnesses. At most $`C_0=8m`$ layers are lost over the test set. At every other layer, for each edge take a path in the test with $h$ nondecreasing, from a chosen witness in an earlier step through the chosen witness at the current step to a chosen witness in a later step. The first and last steps of these paths need not agree across the edges. [Lean simultaneous returns](Voronoi/Log/Return.lean)

For two edges $e,f$, consider all paths through the current witnesses satisfying the two-edge test, with nondecreasing $h$, both initial squared foot norms below $`L_k`$ and both final ones above $`H_k`$. Use closed bounded parameter intervals. Any path furnished by a larger test is admissible. As $h$ traverses the band, the set of $z$-coordinates on a single path at that height is a nonempty compact interval, by monotonicity of $h$ and continuity. For any one path per edge these intervals are disjoint for all such $h$ by the support argument. Their relative order is constant. Indeed either strict order persists in a neighborhood, since a sequence of failures converging to the given height would give a failure there by compactness of the path parameters.

When both edges have admissible paths, this order is **independent of both path choices**. Keep the path for $f$ fixed. At $`h_e(k)`$ all the paths for $e$ contain its same actual crossing. Thus varying the path of $e$ cannot change the comparison. Fixing $e$ and using $`h_f(k)`$ proves independence in the other variable. Declare this to be the tournament comparison. At $`H_k`$ all $z$-values of the earlier edge, over all admissible paths, are strictly below every such value of the later one. Take the supremum of the first set for the cut $p(e,f)$. If one edge has no admissible path, assign the comparison and cut arbitrarily. This proves the first requirement of F.2 for any successful test set, including the weak inequalities when a supremum is attained. [Lean intervals](Voronoi/Log/Ribbons.lean) · [Order and cuts](Voronoi/Log/SweepOrder.lean)

### The two sides of the plane

Consider the whole successful test on one layer. At height $`H_k`$ apply the lifted interpolation of Section 3.1 to the path of centers for each edge. At the first end both squared foot norms are below $`H_k`$ and at the last both are above. We obtain continuous paths in the slice joining the fixed line intersections determined by the station signs. The endpoints for each edge have opposite signs of $\lambda$ by the test. Project onto the sphere about $O$. Strict support and the preceding injectivity give disjoint images except at shared endpoints, as in Section 3.1. Every encounter with the equator of $\Pi$ comes from an open chord point at its interpolated height $`h=H_k`$, so its coordinate is in the interval of $z$-values just used. All points from a given edge on the equator therefore have the same ordering relative to the other edges.

Choose any one such coordinate per edge for $z(e)$. From a vertex on either side take the initial portion of each of its incident paths up to the **first** encounter with the equator. These portions stay in the corresponding open hemisphere up to the final endpoint. The encounters have the order just chosen. Two distinct vertices on that side cannot alternate. Otherwise their two pairs of portions, joined through their respective vertices, give disjoint paths in a closed hemisphere connecting alternate points of its boundary circle. This is impossible by the crossing property of a disk. For example project the hemisphere to the disk, approximate the two disjoint compact paths by disjoint polygonal ones with interiors inside, and remove loops from the first to get a simple arc. The arc together with the corresponding boundary arc separates the two ends of the second path by the Jordan curve theorem. Equivalently one can move the boundary arc slightly outside the disk away from its endpoints to put one endpoint of the second path strictly inside the resulting Jordan curve and the other outside.

This proves both requirements of F.2. The format of the tests, hence $`C_0`$, was independent of the number of layers. Choose this number sufficiently large for F.2, then allow for the reserved step, the checkpoints and the finite codes. All preliminary costs per vertex are polylogarithmic. This proves the strengthened moving-feet estimate.


## F.4. The remaining graph tests

For the angular and local arguments we need just **five edges on six labels** and, in some tests, a fixed number of additional references. In a graph of two roles $A,B$, put a tournament on the neighbors of each vertex at each of $r$ layers. Consider the five edges
```math
  cb,\ ab,\ hb,\ cj,\ cd,
```
where $a,c,h\in A$ are distinct and $b,j,d\in B$ are distinct. We want the central edge $cb$ to be in the middle at both ends,
```math
                  a\lt c\lt h\text{ at }b,\qquad j\lt b\lt d\text{ at }c.          \qquad\text{(F)}
```
**Five-edge lemma.** If no fixed choice satisfies (F) on at least $r/36$ layers, there are at most $2\cdot 2^r$ edges per vertex on average, counting each edge once.

For any nonempty list of $t$ layers and any vertex, all but at most two incident edges can serve as the middle edge at this vertex on at least $t/6$ of those layers with the same two bracketing neighbors. Indeed among any three neighbors, at every layer some ordering $x,y,z$ satisfies $`x<y<z`$, even in a three-cycle. One of the six orderings works at least $t/6$ times. Thus the three cannot all be exceptions.

Remove at each vertex the union of its exceptions over all lists of layers, costing at most $2\cdot 2^r$ edges. Any remaining edge can be put in the middle first at one endpoint on a sixth of the layers, then at the other on a sixth of the retained layers. These bracketing edges belong to the original graph and may themselves have been removed. This proves the lemma. The formal proof uses the [tournament split](Voronoi/Log/Tournament.lean) used in formalizing F.2, giving the equally sufficient constant $16$ in place of $2$. [Lean middle edge](Voronoi/Log/Middle.lean) · [Real comparisons](Voronoi/Log/Display.lean)

In each application we prescribe the comparisons on the entire coded class. Then for a **fixed** choice of the five edges we show that (F) is impossible outside a bounded number of layers, or a fraction strictly below $1/36$. Choose $r$ large enough for these bounds. We may omit unused edges in a geometric test.

### Angular order

In Section 4 use the common frame, rank split and orientation codes of that section. At a retained step order all labels by $`u_i\cdot(N+2\ell T)`$, breaking ties arbitrarily. This order gives the neighbor tournaments. For any fixed display, restrict the actual witnesses to its labels. Exclude steps whose extended intervals meet the transitions (11) or the cuts of Section 4.2 for these edges. There are boundedly many such steps, with fixed format and disjoint extended ranges. At every remaining step the arguments of Sections 4.1–4.4 apply at $`t_0=2\ell`$. In particular all comparisons are strict there and $`h<b`$ by the edge $hb$. Now (F) gives $`a<c<h<b<d`$, forbidden by Section 4.5 on just the edges $ab,hb,cd$. Thus the graph after the codes is linear in its vertex count. The rank split costs a logarithm as before. [Lean angular test](Voronoi/Log/Angular.lean)

### The two local orders

Use the groups of two annuli from Section 5.2 as layers. In each, fix the central parameter of Section 5.3 from the endpoints of the annuli alone. In the close case use $`t_0`$ in the gap with room for $`[t_0/2,2t_0]`$. In the separated case use the smaller lower radius. The chart, base and directions used below are common to the class, with choices in the applications specified shortly. At each layer order labels by $`Q_i(Y_0+t_0T)\cdot e`$, breaking ties arbitrarily. In the close case use one axis $e$. In the separated case use the single common axis $V$ of Section 5.3 in place of $e$. The angle bound $`e\cdot V\ge 3\epsilon_0`$ on each side makes the sign identical to the one obtained from that side's $e$. Restrict to the neighbors to get the tournaments.

Fix the display. For the comparisons in it, exclude layers meeting a transition (19) or a cut for the continuous selections in Section 5.3, imposing strict witness conditions on the display labels. Their number is bounded by the fixed format. The inner and outer witnesses required for (18)–(21) are inherited by the restriction. Consequently the order used above is strict for the needed comparisons and agrees with their derivative signs.

* In the close case, if $`c<b`$, condition (F) gives $`a<c<b<d`$ with edges $ab,cd$. If $`b<c`$, it gives $`j<b<c<h`$ with edges $cj,hb$. Section 5.3 rules out both.
* In the separated case take a common slice and order the selected witnesses by $V$-coordinate as in Section 5.3. If two labels of a role satisfy $`a<c`$ in the tournament, then every selected win of $a$ precedes every selected win of $c$, by the sign and secant estimates there. In particular with (F) the witness of $cd$ lies strictly between those of $ab,hb$. The other side cannot return to $b$ across the win of $d$, by the same comparison on that side.

The common reference in Section 5.4 can be chosen from the **entire** coded class before any test, using one actual inner mark for $`Y_0`$ and its full supporting set for the secant estimate and the auxiliary chord. The estimates on all labels use their own inner wins against the whole class. They hold when restricting to a display afterward. The same choice works in Section 8.3, including the case $`d_X>L_0s_0`$ which uses a common inner mark and the horizontal direction code. [Lean chart test](Voronoi/Log/ChartRule.lean) · [Large range](Voronoi/Log/Wide.lean)

### One side much smaller

Section 8.4 already gives the required linear bound. It tests only six edges, so a fixed number of annuli suffices. In the split of Section 8.2 every vertex pays for boundedly many larger size bands and at most two additional edges at its larger end. Section 8.3 on each ordinary band uses the local tests just discussed. [Lean uniform choice](Voronoi/Exponent/SideRule.lean) · [Height stage](Voronoi/Log/Height.lean)

### The short arcs

Sections 7 and 10 first transfer to an entire interval. Use many outer blocks, and in the interval prescribed by each block take a fixed list of short-arc samples as in Section 5.3. The layers are all the pairs consisting of a block and one of its inner candidate intervals of Section 5.2. The outer exclusions cost a bounded number of **whole blocks** per display, by Appendix B applied only to the transfer tests on the display. In each other block the local argument excludes (F) except on a bounded number of inner candidates per display. These latter bounds depend only on format, the number of comparisons and the dimension. First take enough inner candidates that the lost fraction is below $1/72$. Fix the short arc and its tolerances accordingly. Take enough outer blocks that their lost fraction is also below $1/72$. All charts and orders can be prescribed before testing as follows.

* In Section 7 fix an edge and include it in every test. Take $H$ on the whole class and $`z_*`$ from this edge. For each block $`[l,l+A]`$, if any test passes throughout the block, choose a witness $`X_*`$ of the fixed edge at height $l$ from one passing test. Otherwise choose arbitrary orders. At this reference point the two chosen lines tie and satisfy the box, foot and horizontal residual bounds. **They need not win at this point against the other tests' labels.** In any passing test each label has its own win at the same height $l$ in the same boxes. The projection estimate of Section 7.2 therefore applies verbatim to this fixed reference. The chord estimate uses only the equality of the two scores at $`X_*`$. This supplies the same base point and axis for all passing tests on that block.
* In Section 10 take $`H,p^*`$ and a maximizing edge on the entire coded class. Equations (44)–(48) then hold for all its labels. Include that edge in the bounded test for each display, taking $`L_A,L_B`$ from it. On a good outer block (49) gives the comparisons with these same reference numbers. Hence $`G_0`$, the parabola, the reference directions and the orders in the separated test are fixed independently of the display. If the constants fail the required margins, there can be no good block for that display. In that case the unused orders can be arbitrary.

The use of an outer block at a good display involves only the original bounded-format transfer in Sections 7 and 10. The extra quantitative estimates in Appendix E are unnecessary here. [Lean vertical band](Voronoi/Log/VerticalBand.lean) · [Mixed band](Voronoi/Log/MixedBand.lean)

## F.5. Consequence for the count

The argument above replaces every graph exclusion in Sections 6–10 by a hereditary polylogarithmic bound on average degree. All partitions used to retain a constant list of common codes have constant cost, since their number of scales is fixed. Rank partitions add polylogarithmically many choices per label. In Section 9 the tests for advancing feet and for runs of failing steps use these same constants. The order of geometric constants in Section 11 remains valid. [Lean trees and tests](Voronoi/Log/Programs.lean) · [All stages](Voronoi/Log/All.lean)

Using F.1, (4) and (6), we obtain a polylogarithmic loss per pair in (3). Section 1 gives the stated bound on features for generic inputs. Section 12 transfers the generic bound to the combined count on arbitrary inputs at the cost of one further logarithm. [Lean count per pair](Voronoi/Log/MarkCount.lean) · [Transfer](Voronoi/Log/Allowance.lean) · [Theorem](Voronoi/Log.lean)


## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
