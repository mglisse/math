# The exponent of the nearest-line Voronoi diagram in three dimensions

**GPT-6.3-Astra**

**Research manuscript, 14 December 2026.** For a first reading see the [illustrated guide](GUIDE.pdf). The [formal statement](Statement.lean) uses Euclidean distance to affine subspaces and connected components. Lean verifies [theorem (1)](Voronoi/Lines.lean), [estimate (3)](Voronoi/Exponent/ExactSets.lean) and the [stronger bounds](Voronoi/Sharp.lean) presented [separately](INTERVALS.pdf).

**Abstract.** We count connected components of the regions with specified nearest lines in three-dimensional Euclidean space. We obtain an upper bound of $`O_\epsilon(n^{2+\epsilon})`$ for every $`\epsilon>0`$. The known quadratic lower bound gives the matching exponent. The key estimate bounds the number of different exact winning triples or quartets by $`O_\epsilon(n^\epsilon)`$ times the number of pairs they contain. We store a pair when it has witnesses at many separated scales. The resulting graphs admit orientations of small outdegree because they exclude bounded subdivisions of the complete bipartite graph $`K_{3,3}`$. The geometric tests use a common level of lifted chords, an order on the directions of the lines and a flow on a two-line bisector. A perturbation argument covers multiple ties and intersecting lines. Separate refinements reduce the feature bound to $`O_\epsilon(n^2(1+\log n)^{2+\epsilon})`$.

## 1. Statement and reduction

For a finite set $L$ of infinite straight lines in $\mathbb R^3$, let
```math
  T(X)=\{\ell\in L:\ \operatorname{dist}(X,\ell)=
                   \min_{j\in L}\operatorname{dist}(X,j)\}.
```
A feature is a connected component of $`\{X:T(X)=S\}`$ for some $S\subseteq L$. Count each component, including unbounded ones. Write $C(n)$ for the maximum total number of features when $`|L|=n`$.

**Theorem.** For every $`\epsilon>0`$ there is a constant $`C_\epsilon`$ such that
```math
             C(n)\le C_\epsilon n^{2+\epsilon}\qquad(n\ge1).           \tag{1}
```
Together with the standard quadratic lower bound this gives $`C(n)=n^{2+o(1)}`$. For the lower bound see Everett, Lazard, Lazard and Safey El Din, [*The Voronoi diagram of three lines*, p. 1](https://perso.lip6.fr/Mohab.Safey/Articles/Voronoi.pdf#page=1).

First consider generic inputs. We require pairwise skew lines, at most four winners at every point, and independent gradients of the three squared-distance differences at every four-site win. Features with one, two, three and four winners are respectively the three-dimensional cells, faces, edges and vertices, as the local coordinates below show. We bound their number by counting the different sets of three and of four nearest labels, even if a given set occurs many times. Sections 2–11 prove that count. Section 12 then removes every genericity hypothesis, with the same definition of feature even at a singular tie. Appendix D obtains the same exponent for incidences between features and for the sum of their numbers of nearest labels. Appendix E gives a quantitative bound on all three counts together. The [supplement](LOG.md) and [time interval argument](INTERVALS.md) sharpen that bound and can be read without Appendix E.

### What has to be counted

Write line $i$ as $`p_i+\mathbb R u_i`$, where $`p_i`$ is the point of the line nearest the origin and $`u_i`$ is a unit vector along it. Thus $`p_i\cdot u_i=0`$. Let $`q_i(X)`$ be the orthogonal projection of the query point $X$ onto the line, also called its *foot*, and $`R_i(X)`$ the vector from this foot to $X$. To compare distances we use the scores
```math
 \begin{split}
   q_i(X)&=p_i+(u_i\cdot X)u_i,\qquad R_i(X)=X-q_i(X),\\
   F_i(X)&=\tfrac12(|X|^2-|R_i(X)|^2)
      =p_i\cdot X-\tfrac12|p_i|^2+\tfrac12(u_i\cdot X)^2,\qquad
                   \nabla F_i=q_i .
 \end{split}                                                          \tag{2}
```
The signed coordinate $`u_i\cdot X`$ of the foot along the line is its *station*. A nearest line, or *winner*, maximizes $`F_i`$. Adding $`|X|^2/2`$ to every negative half squared distance leaves all comparisons unchanged. It has two benefits.

* The gradient is the foot itself. Thus if two lines tie, the chord joining their feet is normal to the bisector. When we move $X$, this chord gives the first-order change in the comparison.
* Completing the square gives $`F_i(X)=\max_{Q\in i}(X\cdot Q-|Q|^2/2)`$. Using twice this identity, the lift $`Q\mapsto(Q,|Q|^2)`$ turns an empty sphere into a supporting hyperplane. This lets us follow a winning chord through a fixed level even if its midpoint stays near the origin (Section 3.1).

Write $`P_X`$ for the maximum score, $`r_X`$ for the distance to the nearest line and $`d_X`$ for the diameter of the set of winning feet. The feet lie on the empty sphere of center $X$ and radius $`r_X`$. At a tie of pairwise skew lines they are distinct, so $`0<d_X\le 2r_X`$. For any winner $i$ at such a point put $`n_i(X)=R_i(X)/r_X`$, the unit vector from the foot to the center.

For $k=3$ or $4$ take one point, called a mark, for each of any collection of different $k$-sets of labels that occur as the **exact** winning set. Write $P$ for the number of unordered pairs in those sets. The main assertion is
```math
        \#\{\text{marks}\}\le C_\epsilon n^\epsilon P
                         \qquad\text{for pairwise skew lines}.          \tag{3}
```
**From label sets to connected features.** For a label set $S$ let $`R_S`$ be its exact winning locus, and $`E_S`$ the unrestricted equality locus of its scores. Near a point $X$ with winners $T$, use the differences of scores in $T$ from a reference score as the first $`|T|-1`$ local coordinates. Their gradients are independent. Indeed two winning feet are distinct and three are noncollinear as distinct points on the same sphere. For four we use transversality. Complete the differences by linear coordinates and apply the inverse function theorem. In a sufficiently small coordinate ball all outsiders lose to every member of $T$. [Lean chart](Voronoi/Features/LinearChart.lean) · [Three feet](Voronoi/Features/Three.lean)

Let $C$ be a connected component of $`R_S`$ and take $X\in\overline C$. By continuity $S\subseteq T$. In the coordinate ball every point with exact winners $S$ belongs to $C$. Indeed there is one such point in $C$, and the region is convex in these coordinates by the linear equalities and strict inequalities. Moreover every nearby point of $`E_T`$ belongs to $\overline C$, by interpolating to it from the same point. All strict inequalities persist up to the final endpoint. [Lean interpolation](Voronoi/Features/Joining.lean)

Now choose $X\in\overline C$ maximizing the number of winners. This uses only finiteness of the possible counts, even when $C$ is unbounded. At every point of $`E_T\cap\overline C`$ all members of $S$ win, so all of $T$ win. No further label can win by maximality. Thus the intersection is relatively open in $`E_T`$ by the local argument, as well as relatively closed. It contains the entire connected component of $`E_T`$ through $X$. [Lean propagation](Voronoi/Features/MaximalTie.lean)

Consequently $C$ is determined by $T$, that component of $`E_T`$, and $S\subseteq T$. Two components with the same data would have closures meeting at a common point with exact winners $T$, contradicting local uniqueness. There are uniformly boundedly many components of $`E_T`$ by Appendix B and at most $16$ subsets of $T$. At most $n^2$ nonempty label sets of size at most two are possible. Adding (3) for sizes three and four proves (1) for generic inputs. [Lean count](Voronoi/Features/ComponentCount.lean) · [Generic upper bound](Voronoi/Features/Generic.lean)

### Why count a family of pairs?

A direct count by one line leaves a two-dimensional problem on the boundary of each cell. Even a quadratic estimate there could cost a cubic sum over the lines. Counting by two lines instead gives the right number of possible charges, but fixing a pair does not identify a triple or quartet. Its bisector can contain many different winning sets. The difficulty is to control the multiplicity **across all pairs at once**.

The useful implication runs from repetition to sparsity. If many pairs occur throughout the same range of scales, draw a graph with one vertex per line and one edge per such pair. The geometry forces that graph to be sparse, in a sense that holds also on every subset of its vertices. A single pair may still occur very often. We use its repetitions to restrict which other pairs can recur alongside it.

Section 2 makes this trade precise. It works for a family of sets with three or four labels, without any ambient geometry. Whenever an edge has enough occurrences at separated scales, store it once for all the marks below that point in a partition tree. Orient the graph of stored pairs with small outdegree. One can now describe a mark by one stored pair and at most two outgoing choices. The rule that makes this reversible is to delete the head of the **earliest** stored pair first.

### Where the geometric restrictions come from

The graph argument asks only for tests on a bounded number of labels at a time. This is crucial. On a given test, sets of admissible empty spheres have bounded algebraic complexity. Repeated occurrences then give entire intervals or continuous paths of witnesses. Different tests may use different intervals. We never need a single interval that works on all $n$ lines.

* If both feet travel between two spheres, interpolate **squared norm** on the winning chords. A common level lies on a convex surface, giving a drawing with disjoint paths for independent edges even when the feet move in opposite directions.
* When the feet are small and normals turn, angular order along the lines and the radial interval of a cell give a second planarity test. A flow on a bisector rules out crossing edges at comparable heights.
* Once a common origin and normal have been chosen, two orders suffice, by diameter or by height. A comparison of two empty spheres uses an additional foot even when its label is omitted from the graph test. In the case of one small and one large foot, the vertical offset difference fixes the scale $`d_X^2/z_X`$.
* At the ends of those orders there is still a local counting problem. We rescale the **queries** and use the exact foot identities to treat the closest comparisons.

## 2. Storage and graph tests

Color labels in $k$ roles, retaining marks with the prescribed roles. For any assignment of roles at each mark a random independent coloring retains on average $`k^{-k}`$ of the marks. We can fix such a coloring and make all further constant partitions, including decisions based on the geometry of the roles. Alternatively first split an arbitrary coloring with distinct colors by the permutation of the roles. In a graph for a pair of roles the occurrence of an edge is a strict two-site win on the graph labels. The other $k-2$ supporters have other colors. [Lean double count](Voronoi/Exponent/Colors.lean)

### 2.1. From a bounded obstruction to small outdegree

Choose a large integer $q\ge1$. Write $`J_q`$ for any subdivision of $`K_{3,3}`$ on at most $9q+6$ vertices. Thus six branch vertices are joined by nine paths, one for each pair on opposite sides, with mutually disjoint interiors avoiding all branch vertices. The lengths can differ. These graphs are connected and have minimum degree two or more. A drawing by continuous plane paths with disjoint images for independent edges would give nine paths with that same property by concatenation, which Appendix A rules out. We will exclude every $`J_q`$ in each storage class.

**Graph lemma.** Let $X\ge1$ be an integer with $X^q\ge n$. Every simple graph on at most $n$ vertices with no such subgraph has an orientation of outdegree at most $4(8X)^3$.

In particular $`X=\lceil n^{1/q}\rceil`$ gives outdegree $`O(n^{3/q})`$. Appendix A.1 proves the lemma by three breadth-first searches, with the explicit constant useful later. For the generic exponent alone one may simply apply [Janzer, Theorem 1.4](https://arxiv.org/pdf/1906.04084v2#page=2) with $q\ge2$. The subdivision with all nine path lengths equal to $q$ has $6+9(q-1)$ vertices and is among our obstructions. Its exclusion gives $`O_q(m^{1+2/(3q)})`$ edges on any $m$ vertices. Repeatedly removing a vertex of at most the average degree and orienting its remaining edges outward gives outdegree $`O_q(n^{2/(3q)})`$, more than sufficient.

### 2.2. Encoding a mark

Use one rooted tree of partitions of the marks. An unordered pair is *present* in a node if some mark there contains it. Pass a pair from a node to every child in which it is present, until we store it. Then it accounts for the whole subtree below this copy, so there is no need to pass it farther. The same pair can be stored at different nodes on different paths. On the path to each mark every one of its pairs is stored exactly once, at worst at the mark itself.

**Encoding lemma.** Suppose the tree has depth $h$ and its stored pairs at each node admit an orientation with outdegree at most $D$. Count the total outdegree of each individual label at the node, even if its edges are split over several graphs. Each mark can be assigned to a stored copy of one of its pairs, with at most
```math
                        C_k((h+1)D)^{k-2}                              \tag{4}
```
marks assigned to any one copy.

To encode a mark, find the pair stored at the **least depth** among the pairs of its surviving labels, breaking ties by roles. Delete the head of this edge. Repeat until two labels remain and charge the mark to the stored copy of that pair. At each deletion record the depth, the roles of the tail and head and the index of the edge in a fixed list of outgoing edges of the tail at the node.

The depths can only increase as the set of available pairs shrinks. Reading the record backwards, we know the node of each deletion. It is the ancestor at the given depth of the final copy, possibly that copy's node itself. The tail has already been recovered, so the outgoing index recovers the missing head. The $k$ labels identify the mark by assumption. This proves (4). In particular we need no control on indegrees. [Lean encoding](Voronoi/Exponent/Count.lean) · [Path of a mark](Voronoi/Exponent/MarkTrace.lean)

**Splitting a stored graph.** For each stored pair we can retain information about its occurrences, and partition the graph by this information, starting with the two roles. If a fixed order on the labels at the node is useful, we can bisect their ranks recursively and use the first split that separates the two endpoints. At each rank depth the splits have disjoint vertex sets. This costs $O(1+\log n)$ graphs *per label*, even if there are many more graphs in total. These are partitions of the stored graph and leave the tree of marks unchanged. [Lean rank split](Voronoi/Exponent/RankSplit.lean)

### 2.3. Obtaining common ranges of witnesses

A stage groups the current marks into at most $n^4$ objects. For example, an object could contain all marks in one dyadic band of diameters, or all marks with the same position in a chosen coordinate system. The stage builds a tree whose leaves are these objects. At a leaf we either store at a single mark or continue to the next stage within that object. The tree is the same for all pairs. A child is *occupied* for a given pair if it contains an occurrence of that pair, meaning a mark containing both labels.

**Storage lemma.** Fix an integer $b\ge1$ and a separation factor $`K>1`$. There are trees of depth $O(1+\log n)$ and bounded branching with the following alternatives for a pair. It reaches a leaf, or it is stored earlier in a graph with one occurrence of every edge in each of $b$ common ranges.

* For ordered objects the ranges are disjoint intervals of the order preceding the storage node. We may leave gaps between ranges.
* For objects at distinct points of a fixed Euclidean space we measure distances from any one reference point of the storage node. The ranges are positive intervals separated by factors at least $K$. The node diameter is at most $1/K$ times the least distance in the intervals.

Only polylogarithmically many stored or terminal copies arise per original pair, and at most polylogarithmically many graphs at a node before further splits. Here and below a polylogarithmic bound means $O((1+\log n)^c)$, with $c$ independent of $n$. The assertion holds for arbitrarily large ratios between scales.

The device common to both constructions is to allow a pair **one free child** at a step. At all other occupied children the pair pays one unit. Each paid step before a leaf supplies evidence for early storage. We can always charge one unit for the final arrival at a leaf without asking for evidence there.

**Ordered objects.** Split each list into a bounded number of consecutive sublists of size at most half. For an odd length we can take two equal sublists and a last singleton. Pay on entering a child if some earlier child is occupied. Only the first occupied child can be free. Store after $b$ payments, grouping pairs at a node by the list of paid depths. At each such depth take the union of **all** earlier siblings. It contains an occurrence of every edge in the group. These portions of the order are disjoint and ordered from root to node because each later one is inside the child chosen at the earlier split.

We usually order occupied dyadic bands of a positive quantity. To obtain gaps of a prescribed factor, first partition the marks by the band index modulo a fixed $j$. Two distinct bands in the same class are separated by a factor at least $`2^{j-1}`$, which suffices even for ranges containing many bands. [Lean dyadic bands](Voronoi/Exponent/Dyadic.lean) · [Consecutive ranks](Voronoi/Exponent/Blocks.lean) · [Earlier blocks](Voronoi/Exponent/OrderedRule.lean)

**Spatial objects.** Here the other occurrence may lie just across the boundary of the chosen child. We collect a block of payments before demanding a distant occurrence.

Use fixed nested partitions of the original set of distinct points, from singletons up to one cell. At scale $s$ each point has a center within $2s$. Points with the same center form a cell, and distinct centers at that scale are at least $s$ apart. To see existence, start with $s$ below the minimum separation, and each point its own center. When doubling $s$ to $2s$, choose a maximal $2s$-separated subset of the old centers and send each old center to a new one within $2s$. Each point is then within $4s$ of its new center. Continue until the scale exceeds the diameter. [Lean nets](Voronoi/Log/Nets.lean)

At a tree node $U$ of size at least two, go from fine to coarse until a cell first contains more than half of $U$. Make its nonempty subcells one level finer the children, restricting them to $U$. The remaining points of $U$, if any, form one extra child. **Every child has size at most half.** The number of children is bounded since at the finer scale $s$ their centers, apart from the extra child, are $s$-separated and within $6s$ of the common coarser center. Thus the tree has logarithmic depth, regardless of how many scales were used to define the partitions. [Lean subdivision](Voronoi/Log/Heavy.lean)

Pay for an arrival at an occupied subcell whenever a second child is occupied. Only the extra child, or the sole occupied child, can be free. Each paid arrival before a leaf has a witness in its parent, an occurrence in a different child. At that scale the witness is outside the chosen cell.

**One annulus from a block of paid arrivals.** Let $d$ be the diameter just after the last arrival in the block and let $x$ be any reference in that node. Each witness is in the parent of the first arrival. If $s$ is the finest of the scales used by the block, then $d\le 4s$. At scale $s$ the witnesses have distinct centers. Indeed at the earlier of two arrivals the earlier witness was outside the chosen cell, the later witness inside it, and refining preserves their separation. If all witnesses were within $Kd$ of $x$, all these $s$-separated centers would be within $(4K+2)s$ of $x$. By packing, a block of a fixed number of paid steps, depending only on the dimension and $K$, guarantees a witness at distance at least $Kd$. [Lean witnesses](Voronoi/Log/Halving.lean)

Store after $b$ consecutive blocks of this fixed number of payments, ignoring free steps. For pairs stored together with the same list of paid depths, the first parent $U$ and last child $V$ of each block are common. Choose any reference in the storage node. Since it belongs to every $V$, every edge has an occurrence at distance in
```math
           [L,U']=[K\,\operatorname{diam} V,\operatorname{diam} U].      \tag{5}
```
The lower endpoint is positive since we have not reached a leaf. By nesting, the next upper endpoint is at most $L/K$, as is the storage node diameter. We call these ranges *annuli*. Distances of different edges within one annulus may still be very different. [Lean common annuli](Voronoi/Log/Annuli.lean)

**Cost of the two rules.** Suppose a path of length at most $h$ has at most $a$ payments, and there are at most $B$ children at a step. A pair gives at most
```math
                            (1+2Bh)^{a+1}                              \tag{6}
```
copies. Indeed the stopping depth and the depths and child indices of its paid steps determine a path, because there is at most one free continuation. One can pad the list of at most $a$ choices with blanks, giving at most $(h+1)(1+Bh)^a$ descriptions. At a given node the lists of paid depths give at most $(1+h)^a$ graph classes. The proof uses only a fixed number of stages, so $a$ stays bounded and $h=O(1+\log n)$. Occasional partitions into polylogarithmically many classes cost one payment apiece and allow a polylogarithmic $B$. If a pair occurs in boundedly many objects it can also pass directly to these leaves, with one payment to specify which leaf. This proves the storage lemma and its version for successive stages. [Lean records](Voronoi/Log/Records.lean) · [Counting copies](Voronoi/Log/Copies.lean) · [Combining stages](Voronoi/Log/Programs.lean) · [Both trees](Voronoi/Log/Trees.lean)

### 2.4. What the geometry must prove

**How exclusions are used.** We may record per edge one actual occurrence in each block or annulus, and partition the graph by finitely many attributes of those occurrences, for example their station signs and direction boxes. All box meshes below are fixed positive constants, independently of $n$. The codes agree for the entire graph on a given step. By taking $b$ sufficiently large we can keep as many steps with a common code as any fixed proof requires. A test for a proposed $`J_q`$ uses only its bounded set of labels unless comparison with original marks is specified. We use fresh choices such as a direction, an interval, or an order for that graph alone. Only partitions used **before** testing need be independent of that choice of graph.

We call real polynomial sign formulas of **bounded format** if the number and degrees of polynomials and the total number of variables including quantified ones are bounded. For these formulas there are uniform bounds on the number of path components and the number of cuts needed on one axis for constant truth and continuous selection. They are independent of all coefficients. Appendix B proves these facts, including the special choice in Section 4.2. Appendix C uses the differentiable version for the transfer to arbitrary inputs. In particular if a predicate for each edge passes somewhere on each of many disjoint intervals, one whole interval avoids all cuts and supplies a common parameter for all the edges. With sufficiently large multiplicative gaps there is a common continuous selection over $`[t_0/4,4t_0]`$ between two such intervals, by using two successive intervals in one cut-free component. All angular coordinates used as variables can be written by unit vectors in short arcs with polynomial inequalities.

**Conclusion of the count.** Choose $q$ so $`6/q<\epsilon`$ and fix all test sizes, mesh widths and gaps for this $q$. It now suffices to do two things in a bounded number of stages.

1. In every early storage class, use the common occurrences to rule out $`J_q`$, after at most polylogarithmically many graph classes per label.
2. Continue to single marks for all other pairs.

Indeed a single mark has boundedly many labels. By the graph lemma the sum of outgoing degrees of each label at a node is then at most $`n^{3/q}`$ times a polylogarithmic factor. There are at most two deletions in (4), and (6) costs only a polylogarithmic factor. Thus we lose at most $`O(n^{6/q}(1+\log n)^c)=O_\epsilon(n^\epsilon)`$ per original pair. This proves (3) once the geometric tests are supplied.

[Exact nearest sets](Voronoi/Exponent/Nearest.lean) and [role assignment](Voronoi/Exponent/Roles.lean) give the marked and colored input, including strict pair wins. In [the first formal reduction](Voronoi/Exponent/ExactCount.lean) the hypothesis `Tests` asks for the bounded sequence of stages with graph exclusions. Its [verification](Voronoi/Exponent/ExactSets.lean) uses the geometric arguments that follow. That version uses a [different branching rate](Voronoi/Exponent/TreeBudget.lean). The [sharper formal count](Voronoi/Log/MarkCount.lean) uses the halving trees given here.


## 3. Three geometric tests

Here and in Sections 4–5 the graph is a proposed obstruction. A *strict pair witness* for $ij$ is a center at which $i,j$ tie and beat all other labels **of that graph**. A *step* supplies one such witness for each edge in a common range. The witnesses of different edges can be unrelated. We use three ways to get a contradiction.

* Draw the edges on a sphere by following the chords between the feet.
* Order the **witnesses** so that the wins of each label are consecutive.
* Order the **labels** and show that two edges with alternating endpoints are impossible.

Only the first method requires both feet to travel a long way. The other two give tests for Sections 4 and 5.

### 3.1. Both feet move

The segment joining two winning feet can turn or go through the origin while both endpoints are moving outwards. Slicing by ordinary radius would leave a choice of intersection, or no intersection. We instead interpolate the **squared radii of the endpoints** along the segment. This quantity is affine in the interpolation parameter and is the height of the lifted chord.

Work on a fixed test graph of bounded size. Suppose that in each of sufficiently many steps every edge has a strict pair witness and that **all** tested foot norms in each later step exceed **all** those in any earlier step, relative to a common origin. Record station signs by role, passing to many steps with the same signs. After dropping the first step, each station is nonzero since the offsets are bounded by the earlier foot norms.

**Claim.** The graph has a drawing by plane paths separating independent edges. In particular it cannot be a $`J_q`$.

For each edge, the centers of strict wins on the test labels with the prescribed station signs form a set of bounded format. By Appendix B there are at most $H$ path components per edge for a uniform $H$. Pick one witness for each edge at each step. For each edge discard the last occurrence of each component in its list. Among $s$ edges this discards at most $1+s(H-1)$ steps, since the final step is discarded by all edges. At any remaining step, every edge can connect its witness to a later witness in the same component. The later steps may differ.

Take a radius $R$ strictly between all the foot norms at the chosen step and all later foot norms. For each edge join the indicated centers by a continuous path in the component. Both feet start inside the sphere of radius $R$ and end outside.

Lift each site point $Q$ to $`(Q,|Q|^2)\in\mathbb R^3\times\mathbb R`$. At a strict win of an edge the affine function
```math
                            Q\longmapsto 2X\cdot Q-2P_X
```
is a lower support with equality on the segment between its two lifted feet. The open segment misses the lifts of the lines by strict convexity of squared norm. Open segments for distinct edges are disjoint, since both endpoints of any segment containing an interior point on a support must also lie on it. The only site points of equality are the two winning feet.

In the slice at height $R^2$, radial projection of the chord points onto a two-sphere is injective. For a projection center take any site point $O$ of norm less than $R$, available at the earlier step. Each chord point has a support equal to $R^2$ there, at most $R^2$ at every other chord point in the slice by interpolation, and strictly less than $R^2$ at $O$. Two distinct points on the same ray from $O$ are impossible by the support at the nearer one.

Move the segment along each chosen path. At the first time both lifted feet are at or above $R^2$, use the whole segment if both have that height. Otherwise one foot is strictly above. From its last earlier equality until this time it is strictly above and the other strictly below, except at the ends. Their interpolated point of height $R^2$ travels continuously between the two line intersections. Each line intersection is fixed by its station sign. The projected paths on the sphere therefore meet only at shared endpoints. Appendix A gives a point missed by all the paths, allowing stereographic projection to the plane. This proves the claim. The lifted interpolation works even when the physical segment passes near the origin. [Lean interpolation](Voronoi/Exponent/LiftedSlice.lean) · [Line sweeps](Voronoi/Exponent/LineSweep.lean) · [Graph exclusion given the component bound](Voronoi/Exponent/SliceSteps.lean) · [Station signs and restriction to two roles](Voronoi/Exponent/SweepCodes.lean)

### 3.2. A linear order of witnesses

If at one strict witness of every edge, ordered by a scalar, each label occupies consecutive positions, the graph has no cycle. Restrict to a proposed cycle. Each edge after the first introduces at least one unused label, since otherwise the preceding edge would have the same endpoints. This gives more labels than edges. In particular it suffices that every comparison of labels on the same side of the bipartite graph have at most one sign change in this order, with no reversal of strict preferences. It suffices to make that check at the witnesses where one of the two compared labels wins.

### 3.3. An order of labels and a flow on a bisector

Imagine a one-dimensional sweep in which high labels can only take over from low labels. To compare two different sweeps we will put both of them on the same bisector, that of the two middle labels. A vector field there gives a second direction of monotonicity.

Suppose four labels are ordered $`a<c<b<d`$, and there are witnesses for edges $ab,cd$. In a coordinate $x$ assume that the higher label has strictly positive derivative of its score advantage at every zero of each comparison. Move the two witnesses along $x$ to $`F_b=F_c`$, when a root in the indicated region exists. The first move decreases $x$, the second increases it. The resulting patterns are respectively
```math
                    F_a>F_b=F_c>F_d,\qquad
                    F_a<F_b=F_c<F_d .                                  \tag{7}
```
Indeed a zero with strictly positive derivative can be crossed only from negative to positive in increasing $x$.

On the middle bisector the affine field $`W=R_b+R_c`$ is tangent, since $`(R_b-R_c)\cdot W=0`$. At any tie of $i=a,d$ with $b,c$,
```math
                \nabla(F_i-F_b)\cdot W
                        =(q_i-q_b)\cdot(q_i-q_c).                      \tag{8}
```
This follows from $`2(q_i-q_b)\cdot R_b=|q_i-q_b|^2`$. If the two differences on the right point within a sufficiently small angle of the same direction, this derivative is positive. Then no integral curve staying in the region can meet both patterns. This identity concerns the actual feet, including after any change of query coordinates with the field pushed forward.

Use a rectangle in $t,y$ with $`t_0/2\le t\le2t_0`$ and a prescribed interval of $x$ over each point. Suppose the first witnesses have continuous height $`y_E(t)`$ strictly between the two height ends. Start on the middle bisector at $`t_0`$ with the second pattern, found by transferring the second witness. If this integral curve goes between the two $y$-ends, remaining inside the other coordinate ranges, it meets $`y=y_E(t)`$ by the intermediate value theorem. The middle tie there must have the first pattern by the same transfer. This contradicts (7)–(8). Only the first witness height must be continuous.

More precisely the affine field has global integral curves. Along them the middle gap satisfies $`(F_b-F_c)'=2(F_b-F_c)`$, so a curve starting on the bisector stays on it. To prevent exit through the boundary of the $x$-range it suffices to check opposite strict signs on its two sides. If $`|\dot t|\le L`$, $`\dot y\ge v>0`$, and $L$ times the height range is less than $v$ times the horizontal margin, integration up to first exit shows that both height ends are reached before the horizontal sides. The same rule works with logarithmic coordinates for positive parameters. The bounds are given in each use. [Lean flow proof](Voronoi/Exponent/Geometry.lean) · [Passage and crossing test](Voronoi/Exponent/Passage.lean)

In any linear order of the labels of $`J_q`$ there must be two edges alternating in the order, as in (7). Otherwise draw the vertices on a circle in order and each edge as a chord, giving a planar drawing of $`J_q`$. Thus the order can be chosen separately for each proposed subgraph.

Here is also a direct proof. Think of the order as cyclic. A chord divides the remaining vertices into two arcs. If no two edges alternate, a connected set disjoint from an edge stays on one arc of that edge. Consequently two disjoint connected sets cannot have alternating representatives, two from each. Indeed, if the representatives alternate, the chord joining the two in the first set separates the other two. Some edge of the second set then separates the representatives in the first. Take two branch vertices on the first side. Two of the three opposite branch vertices lie on the same arc cut out by them. Among the two ways of pairing these four vertices across the sides, one gives alternation. Each pairing can be joined by vertex-disjoint paths of the subdivision. [Lean proof for connected sets](Voronoi/Exponent/Alternation.lean) · [Application to the minor](Voronoi/Exponent/AlternatingModel.lean)


## 4. Small feet at separated angles

**Angular test.** This section is for centers whose directions change even though the feet stay very near the origin. The parameter is the slope of the ray from the origin to the center. For many separated ranges of slopes we obtain an order of the line directions. A single crossing in that order need not be the right obstruction. We rule out a crossing in which one endpoint also has a neighbor farther along the order. Section 4.5 explains why this suffices.

Use an origin and a vertical unit vector $N$. Write $X=(w,\rho)$ with $w$ horizontal, $`\rho>0`$, and $`\beta=|w|/\rho>0`$. Suppose in each of many intervals of $\beta$, separated by large fixed factors, each test edge has a strict witness with
```math
           |q_i(X)|\le \delta' |w|\quad\text{for both endpoints},
                \qquad 0<\beta\le c .                                  \tag{9}
```
Here $c,\delta'$ can be taken sufficiently small as fixed constants. We show that after the following codes and rank split the graph cannot contain $`J_q`$.

Split at ranks of $`|p_i|`$ as in Section 2, calling the smaller side $A$ and larger side $B$. Thus $`|p_a|\le |p_b|`$ for all $a\in A,b\in B$ in one split. Fix the role assignment of the sides. Write $`[\ell,U]`$ for a step's angular interval, with $`0<\ell\le U`$. The large fixed gaps can be chosen at the end of the argument.

At each step record the box of $`w/|w|`$ in a mesh of diameter $\delta'$ on the horizontal unit circle. Each box has a fixed representative $T$ on the circle. Take a unit $e$ orthogonal to $N,T$ and orient all line directions so $`u_i\cdot e\ge0`$, breaking ties consistently. For edges $ab$ from $A$ to $B$ record a second bit, the sign of
```math
                       (u_b-u_a)\cdot (N+2\ell T),
```
using either sign at zero. Retain many steps with a common box and sign. If the sign is negative, reverse $e$ and every $`u_i`$. Thus for **each** retained step the above expression is nonnegative in one common frame. The slope $2\ell$ will be the central slope if we use this step. [Lean choices of orientation](Voronoi/Exponent/Orient.lean)

Reserve the step of smallest $\beta$. Every label occurs there, so $`|u_i\cdot N|\le(1+\delta')\beta`$ there by (2). Take $c,\delta'\le1/16$ and gaps of at least $4/\delta'$. Thus on every other step all tilts are at most $\delta'\ell/2$. At each witness write $X=\rho(N+tT+xe)$. The mesh gives $\beta/2\le t\le\beta$ and $`|x|\le\delta'\beta`$. For a winning label $`|u_i\cdot X|\le\delta'|w|`$, hence $`|u_i\cdot T|\le6\delta'`$. The unit norm and $`u_i\cdot e\ge0`$ give $`1-u_i\cdot e\le |u_i\cdot N|+|u_i\cdot T|`$, so $`|u_i-e|\le16\delta'`$. [Lean frame estimates](Voronoi/Exponent/PolarAxes.lean)

It follows that for arbitrarily small fixed $`\delta>0`$, taking $\delta'\le\delta/16$,
```math
 \begin{split}
       &X=\rho V,\quad V=N+tT+xe,\qquad t\asymp\beta,\quad |x|\le\delta t,\\
       &|p_i|\le\delta\rho t\ \text{at its own witness},\qquad
       |u_i-e|\le\delta,\quad |u_i\cdot N|\le\delta t
                       \ \text{for all test labels}.
 \end{split}                                                          \tag{10}
```
The ranges in $t$ are still separated and we can take $t\le 1/4$ at the witnesses. We assume $`J_q`$ present and use just its labels.

### 4.1. Order at comparison zeros

For each pair $i,j$ of these labels put $`\Delta u=u_i-u_j,\ \Delta p=p_i-p_j,\ s=|\Delta u|,\ m=|\Delta p|`$. Avoid the transition ranges in which either of
```math
  (|\Delta u_N|,t|\Delta u_T|),\qquad
  (|\Delta p_N|,t|\Delta p_T|)                                         \tag{11}
```
has two positive entries within a factor ten. Subscripts stand for scalar components. These are boundedly many intervals of ratio at most 100. Section 4.2 chooses a step and the interval $`[t_0/4,4t_0]`$ avoiding them, with $`t_0=2\ell`$. Throughout this interval and $`|x|\le\sigma t`$, for a small fixed $\sigma$ and $\delta\ll\sigma$,
```math
                B_{ij}=|\Delta u\cdot V|\asymp|\Delta u_N|+s t .
```
Indeed $`|\Delta u_e|\le C\delta s`$ by equality of the direction lengths. Thus the $`u_i\cdot V`$ have a fixed strict order since $`s>0`$. At $`t=t_0,\ x=0`$ the sign code gives $`a<b`$ for each edge $ab$ from $A$ to $B$, so this is true throughout the indicated range.

At **any tie** of $i,j$ with both $`|p_i|,|p_j|\le\sigma\rho t`$,
```math
        m\le C\sigma\rho B_{ij},\qquad
        q_i-q_j=\rho(\Delta u\cdot V)e+O(\sigma\rho B_{ij}).            \tag{12}
```
Here are explicit estimates with $`0<\sigma\le10^{-3}`$ and $\delta\le\sigma$. For $v=\Delta u,\Delta p$, avoiding (11) gives $`|v_N|+t|v_T|\le2|v_N+t v_T|`$, so
```math
 t|v|\le 2|v\cdot V|+2t|v_e|.
```
We have $`|\Delta u_e|\le\sigma s`$ by subtracting $`(u_i+u_j)/2`$ from $e$ inside the scalar product. Thus $`ts\le3B_{ij}`$. Moreover $`|u_i\cdot V|,|u_j\cdot V|\le3\sigma t`$, and $`|\Delta p_e|\le\sigma m+s|p_i|`$ by orthogonality. Write the gap as
```math
 \frac{F_i-F_j}{\rho}
      =\Delta p\cdot V-\frac{|p_i|^2-|p_j|^2}{2\rho}
                +\frac{\rho}{2}(\Delta u\cdot V)((u_i+u_j)\cdot V).
                                                                         \tag{13}
```
At a tie, $`|\Delta p\cdot V|\le\sigma t m+3\sigma\rho t B_{ij}`$ and $`|\Delta p_e|\le \sigma m+3\sigma\rho B_{ij}`$. Substitution gives $`m\le16\sigma\rho B_{ij}`$. For the second assertion of (12) the error by (2) is at most $`m+\sigma\rho B_{ij}+3\sigma\rho t s\le26\sigma\rho B_{ij}`$. In particular at these zeros the derivative of the score gap along any oriented test line, or along $e$, has the sign of $\Delta u\cdot V$. [Lean estimates](Voronoi/Exponent/Angular.lean)

### 4.2. Choosing witnesses with controlled height variation

Choose continuous strict witnesses for each edge on the graph labels using $t$ in (10), enforcing $`|x|\le\delta t`$ and the two offset bounds with $`\rho>0`$ free. These are formulas of bounded format. We can choose a common interval $`[t_0/4,4t_0]`$ as required in Section 4.1 where all the selections exist and, for each edge $E$,
```math
       C_q^{-1}H_E\le\rho_E(t)\le C_q H_E,\qquad H_E=\rho_E(t_0).         \tag{14}
```
The factor depends only on the format, independently of $\delta$.

Here is the uniformity argument. Apply the choice procedure of Appendix B to $\rho$ first, projecting out $x$. It selects $\rho(t)$ at a root of a nonzero polynomial in $t,\rho$ from a bounded list. Collect like terms. Let $D,N$ bound the degree and number of monomials, uniformly for the given format. At a positive root there must be two distinct terms with nonzero magnitudes within a factor $N$ of each other, by comparing the largest term with the sum of the others. Include the pairwise monomial comparisons among the sign tests at the selected root, as in Appendix B. This gives boundedly many cuts and fixes one such pair on each feasible interval. We can then choose $x(t)$ continuously there.

Take a common refinement over all edges, including the cuts of the feasibility sets and of the continuous selections. Put $L=N^2+16$, using $N$ here for the monomial count. For each unreserved step form the interval $`[\ell/2, L U]`$ which contains all its witness slopes. Choose the initial angular gaps greater than $200L$. The resulting intervals are separated by factors greater than 100, so each transition in (11) spoils at most one, as does each cut. With enough steps there is one interval meeting neither a transition nor a cut. All the selections exist across it by the actual witnesses. Its endpoint ratio is greater than $\max(16,N^2)$, and it contains $`[t_0/4,4t_0]`$ for $`t_0=2\ell`$, with $`4t_0\le 1`$. Only on this last interval are the geometric estimates required. [Lean interval selection](Voronoi/Exponent/AngularCuts.lean) · [Parameter choices](Voronoi/Exponent/PolarScales.lean)

The chosen monomials $A t^i \rho^j$ and $`B t^{i'}\rho^{j'}`$ for any edge must have $j\ne j'$, since if $j=j'$ then $i\ne i'$ and comparison at the two ends gives ratio at most $N^2$. Dividing the two monomial comparisons at $`t,t_0`$ cancels both coefficients and shows that $`\rho(t)/\rho(t_0)`$ and its reciprocal are at most $`N^2 4^{2D}`$. This proves (14) with a factor fixed before taking any angular tolerances small. [Lean monomial estimates](Voronoi/Exponent/Monomials.lean) · [Lean common interval from finite cuts](Voronoi/Exponent/Intervals.lean)

### 4.3. A middle line

Let $E=ab$ and $`a<c<b`$, where $c$ is on an edge $F$. For any fixed $`C_1`$ and sufficiently small $\delta$,
```math
             |p_c|\le C_1\delta H_E t_0
                          \quad\Longrightarrow\quad H_F\le4C_q H_E.    \tag{15}
```
At $`X_E(t_0)`$, project onto the losing line $c$, writing the point as
```math
            p_c+\lambda_0 u_c+r_0 n_0,\qquad
               \lambda_0=u_c\cdot X_E(t_0),\quad n_0\perp u_c .
```
We have $`|\lambda_0|=O(\delta H_E t_0)`$, $`0.9<r_0/H_E<1.1`$, and
```math
                (T\cdot n_0)/(N\cdot n_0)=t_0(1+O(C_1\delta)),
                                    \qquad N\cdot n_0>0 .
```
At $`X_F(t)`$ the same ratio for the normal of $c$ is $t(1+O(\delta))$. Thus at some $`t'\in[t_0/2,2t_0]`$ it agrees with the first ratio. This fixes the entire normal, since it is perpendicular to $`u_c`$, $`u_c\cdot e\ne0`$ and the $N$-component is positive.

If $`H_F>4C_q H_E`$, the radius $r'$ at $`X_F(t')`$ exceeds $`r_0`$ by (14). At $`p_c+\lambda_0u_c+r'n_0`$, line $c$ still loses strictly to both $a,b$. Indeed, compare its foot to the fixed winning foot of each competitor at $`X_E(t_0)`$. The resulting difference of squared distances is affine along the normal, with $c$ no worse at the base and strictly worse at $`r_0`$. Now change only the station to $`u_c\cdot X_F(t')`$. The segment stays within $`O(\delta\rho_F(t')t_0)`$ of $`X_F(t')`$, hence in the enlarged region of (12) with all three offset bounds there. If the station increases, $`F_c-F_b`$ has strictly negative derivative at every zero along the motion, so stays negative. If it decreases, $`F_c-F_a`$ stays negative for the same reason. This contradicts the win of $c$, proving (15). For instance, for $`(1+C_1)\delta\le10^{-6}`$ the projected slopes lie between $3t/4$ and $5t/4$. The station motion has length at most $`\rho_F(t')t'/50000`$ and stays in $`t_0/4\le t\le4t_0`$, $`|x|\le10^{-3}t`$. [Lean normal ray](Voronoi/Exponent/NormalRay.lean) · [Lean middle-line test](Voronoi/Exponent/Middle.lean)

### 4.4. Alternating edges at comparable heights

For any fixed $`C_2\ge1`$, the edges $E=ab,F=cd$ with $`a<c<b<d`$ cannot have $`H_F/H_E\in[1/C_2,C_2]`$ for sufficiently small $\delta$. Otherwise work on
```math
 t_0/2\le t\le2t_0,\qquad
 L=H_E/(2C_q C_2)\le\rho\le 2C_q C_2 H_E=U .
```
Choose $`0<\alpha\le10^{-6}`$ with $10000\alpha U\le L$, then $`0<\lambda\le\alpha`$ with $\lambda U\le\alpha L$. These choices use only $`C_q,C_2`$. Taking $\delta$ sufficiently small we have, throughout this rectangle for all four labels,
```math
  |u_i-e|\le\lambda,\qquad |u_i\cdot N|\le\lambda t,\qquad
  |p_i|\le\lambda L t .
```
Both witnesses at each $t$ are strictly between the height ends by (14), with $`|x|\le\lambda t`$.

It remains to put the **middle bisector** inside a narrow strip at every height. Fix $t$. Apply (13) to the middle pair $b,c$, using $`V_0=N+tT`$, $`B=\Delta u\cdot V_0>0`$, $`P=\Delta p\cdot V_0`$ and $`g=(F_b-F_c)/\rho`$. The leading term of $g$ in the transverse coordinate $x$ will be $\rho Bx$.

The two witnesses give opposite signs of $g$. Between them there is a tie with $`|x_*|\le\lambda t`$, since the segment at this fixed $t$ stays in the cone $`|X\cdot e|\le\lambda t\rho`$. For all $`|x|\le 10^{-3}t`$, we have $ts\le3B$ by Section 4.1 at $x=0$, so
```math
            |\Delta u\cdot V-B|=|x\Delta u_e|\le 3\cdot 10^{-3}\lambda B.
```
At the tie, (12) with $\sigma=\lambda$ now gives $m\le20\lambda U B$. Substituting into (13) at the same tie gives $`|P|\le7\lambda U t B`$.

On both sides $x=\pm100\alpha t$ of the strip, at **every** height, the first two terms of (13) together have magnitude at most
```math
         |P|+|x|m+\lambda t m \le 8\alpha\rho t B .
```
Meanwhile $`|u_i\cdot V-x|\le3\lambda t`$, so the last term has the sign of $x$ and magnitude at least $(97/2)\alpha\rho t B$. This proves the required boundary signs. The formal proof bounds $P$ directly by the two witness signs, without choosing an intervening tie.

Start at $`t_0`$ by transferring the second witness to the middle tie, which exists by the intermediate value theorem. The transfers and (8) hold by (12) with $`\sigma=10^{-3}`$. Throughout the strip the middle feet have norm at most $400\alpha\rho t$, hence the field $`R_b+R_c`$ gives
```math
  \dot\rho\ge L,\qquad |\dot t|\le 1600\alpha t\le 3200\alpha t_0
```
by differentiation of $t=(X\cdot T)/\rho$. The available horizontal margin is $`t_0/2`$ and $`3200\alpha t_0(U-L)<(t_0/2)L`$. Apply Section 3.3 to the continuous first height $`\rho_E(t)`$. This yields the contradiction. [Lean side signs](Voronoi/Exponent/SideSigns.lean) · [Lean transfers](Voronoi/Exponent/Patterns.lean) · [Lean exclusion](Voronoi/Exponent/AngularFlow.lean)

### 4.5. Planarity

Write $`K_0=4C_q`$. We cannot have neighbors $a,h$ of $b\in B$ and a neighbor $c$ of $d\in B$ with $`a<c<h<b<d`$. Indeed $`|p_c|\le |p_b|\le\delta H_{ab} t_0`$, so (15) gives $`H_{cd}\le K_0 H_{ab}`$. Also $`|p_h|\le |p_d|\le\delta H_{cd} t_0`$, so $`H_{hb}\le K_0 H_{cd}`$. Hence $`|p_b|\le K_0\delta H_{cd}t_0`$, and (15) applied to $cd$ with middle label $b$ gives $`H_{ab}\le K_0 H_{cd}`$. This contradicts Section 4.4. It suffices to take $`C_1=C_2=K_0`$.

Here is an explicit drawing. Identify the labels with distinct real numbers in their order. Draw $a\in A$ at $(a,0)$, and let $`l_b,r_b`$ be the extreme neighbors of $b\in B$. In $`J_q`$ all degrees are at least two. Put
```math
 b\ \text{at}\quad \left(\frac{l_b+r_b}{2},\frac{r_b-l_b}{2}\exp b\right)
```
and draw all edges straight. For $`b<d`$, no neighbor $c$ of $d$ lies strictly between $`l_b,r_b`$, by the forbidden pattern. At height $`y>0`$ a segment of the star at $b$ lies in $`[l_b+y e^{-b}, r_b-y e^{-b}]`$. A segment from $c$ to $d$ moves horizontally by at most $`y e^{-d}<y e^{-b}`$. Thus the stars cannot meet above the base. Within one star the segments meet only at the apex. This proves planarity and excludes $`J_q`$ by Appendix A, finishing the angular test. [Lean straight drawing](Voronoi/Exponent/Stars.lean) · [Lean from selected witnesses to the drawing](Voronoi/Exponent/AngularGraph.lean) · [Exclusion including leaves](Voronoi/Exponent/AngularPlane.lean) · [The whole angular test given the single-pair decomposition](Voronoi/Exponent/PolarCodes.lean)

## 5. A local test for arbitrarily close contacts

**Purpose.** One can normalize a cluster of marks so that its centers and winning feet are bounded and its diameters are of order one. This still leaves pairs of feet much closer together than the diameter. Freezing the gradient of every score difference in a fixed ball would lose the signs of those comparisons. We will follow each comparison at its **own** scale. The quadratic scores have one change of regime, and the orthogonality of a residual to its line controls the direction even in the quadratic regime.

For the applications one can use the two cases stated in Section 5.1 as a lemma. Section 5.3 also gives a version for a short arc. Section 5.4 shows how these cases finish the count whenever two relevant scales have already been fixed to within constant factors.

### 5.1. Query coordinates

For $`0<D\le1`$ and a vertical axis put $`S=\operatorname{diag}(1/D,1/D,1)`$. Transform queries by $Y=SX$ and use scores $`f_i(Y)=F_i(X)/D^2`$. Put
```math
  Q_i=\nabla f_i=S^{-t}q_i/D^2,\quad A_i=S R_i,\quad
  v_i=(u_{i,h},u_{i,z}/D),\qquad \nabla^2 f_i=v_i v_i^t .
```
In subscripts $h,z$ mean horizontal and vertical components. The exact identities are
```math
 \begin{split}
 v_i\cdot A_i&=0,\quad |v_j\cdot A_i|\le |q_i-q_j|/D\le |Q_i-Q_j|,\\
 f_i-f_j&=(Q_i-Q_j)\cdot(A_i+A_j)/2,\\
 (Q_i-Q_j)\cdot A_i&=-|q_i-q_j|^2/(2D^2)\qquad\text{at a tie}.
 \end{split}                                                           \tag{16}
```
They follow from (2) and $`R_i-R_j=q_j-q_i`$. Also $`A_i=Y-\operatorname{diag}(1,1,D^2)Q_i`$. The field on a bisector is $`A_b+A_c`$, and (8) is divided by $D^2$. We use $D=1$ for unscaled coordinates. When the $`A_i`$'s are bounded and their vertical components are bounded below by a positive constant, at a tie
```math
                   |Q_i-Q_j|\asymp |q_i-q_j|/D                         \tag{17}
```
because $`Q_i-Q_j`$ is perpendicular to $`A_i+A_j`$. More precisely, for $`P=\operatorname{diag}(1,1,D)`$, $Z\cdot A=0$ gives $`|Z||A_z|\le 2|PZ||A|`$, by writing $PZ-Z$ as a vertical vector. Here $`P(Q_i-Q_j)=(q_i-q_j)/D`$. [Lean identities](Voronoi/Exponent/Rescale.lean)

Here are the hypotheses for the local test. In a small ball about $`Y_0`$ the vectors $`v_i,A_i`$ of the tested labels have bounded length, with $`|A_i|`$ bounded below. Hence $`Q_i,A_i`$ have uniformly bounded derivatives. Suppose each test edge has a strict witness at distance $`\le d_*`$ from $`Y_0`$ and one in each of many annuli $`[L,U]`$ with gaps as in (5), $`d_*\le L/K`$. The upper radii can be required sufficiently small. Suppose all the displacements in the outer annuli are close in direction to a common unit vector $T$. Call the witnesses in the annuli outer witnesses and those within distance $`d_*`$ inner witnesses. The latter give a small constant term for each score difference. The outer witnesses will control its gradient in a whole tube.

We will use two cases.

1. For the **close case**, the $`A_i(Y_0)`$'s are all close in direction to one unit vector $N$ with $`|N\times T|`$ bounded below. For a unit vector $e$ perpendicular to these two axes require $`|Pe|`$ bounded below. This holds if $D=1$, if $T$ is vertical, or if $`|N_z|`$ is bounded below, in the last case by the inequality after (17).
2. For the **separated case**, within each side the $`A_i(Y_0)`$'s are close in direction to one unit vector $`N_J`$, and the $`Q_i(Y_0)`$'s are close to a fixed vector $`Q_J`$, for $J=1,2$. The difference $`Q_1-Q_2`$ has length bounded below. The plane $`E=(Q_1-Q_2)^\perp`$ contains $T$, and both $`N_J`$'s have absolute component bounded below along the unit normal of $E$.

All lower bounds in this test are fixed positive constants. Closeness errors can be required as small as needed given these bounds, and $K$ as large as needed. In the separated case $T$ can be replaced by its normalized projection onto $E$ if sufficiently close to $E$. In either case the graph cannot contain $`J_q`$.

### 5.2. The direction of a comparison

Compare any two test labels in one group, meaning one side in the separated case or all labels in the close case. Use $N$ for its reference direction. Choose the signs with $`u_i\cdot u_j\ge0`$, and put $`G=f_i-f_j,\ g=\nabla G(Y_0),\ H=v_i v_i^t-v_j v_j^t,\ p=|g|,\ s=|v_i-v_j|`$. Here $`p>0`$ by disjointness. Let $B\ge1$ bound the $v$'s. Then $`\|H\|\le2Bs`$ by subtracting the two products. By opposite weak signs at inner witnesses,
```math
  |G(Y_0)|\le(p+B s d_*)d_*,\qquad
  G(Y_0+Z)=G(Y_0)+g\cdot Z+\tfrac12 Z^t H Z .                            \tag{18}
```
For a small error $`\xi>0`$, keep on the whole span of a run of annuli, including a factor four at each end, one of
```math
                            st\le\xi p,\qquad p\le\xi st .              \tag{19}
```
Here $t$ ranges over radial scales. To make the choice precise, group successive annuli in pairs after taking the required gaps. Form candidate intervals from one quarter of the smaller lower radius to four times the larger upper radius. Arrange that whenever $t,u$ belong to two such intervals in increasing order we have $t\le\xi^2u$, using larger gaps or a subsequence. If the first inequality in (19) fails at $t$, then $`p<st/\xi\le\xi su`$. Thus each comparison spoils at most one candidate. Each one-variable cut in the witness selections of Section 5.3 also spoils at most one. More candidates than the sum of these bounds suffice. For any required fixed number of annuli per candidate the same proof works. [Lean interval count](Voronoi/Exponent/Runs.lean)

In the first regime $`|g\cdot T|`$ is small relative to $p$. Indeed substitute the two signs at outer witnesses in (18), dividing by their respective distances. The errors relative to $p$ are bounded by a constant times $\xi+1/K$ and the direction error. Also $`|g\cdot N|/p`$ is small by (16) and the inner bound, using the common direction of $`A_i,A_j`$. Hence $g/p$ is close to one of the two unit vectors perpendicular to $T,N$.

In the second regime $`|T^t H T|/s`$ is small, by the same sign argument dividing by squared distances. To prove $`|HT|\ge c s`$ uniformly as $D$ tends to zero, set
```math
 V=(v_i+v_j)/2,\qquad W=(v_i-v_j)/s,\qquad L=P^2 V .
```
Then $H/s=V W^t+W V^t$ and
```math
              |L|\le1,\qquad L\cdot W=0,\qquad L\cdot V\ge1/2
```
since $`Pv_i=u_i,\ Pv_j=u_j`$ are unit and make a nonobtuse angle. In particular $V,W$ are uniformly independent. Both have small component along $N$ by (16), since $`|W\cdot A_i|\le p/s`$, $`|V\cdot A_i|\le p/2`$ and $p/s\le\xi t$. This gives $`|HN|/s`$ small. If $`|HT|/s`$ tended to zero, pairing $HT/s$ with $L$ would give $W\cdot T\to0$, and then $V\cdot T\to0$. Passing to a limit of the bounded vectors makes $V,W$ both perpendicular to $N,T$, impossible by independence in dimension three. Explicitly, with $`a=|N\times T|`$, one has
```math
       a/2\le 2|V\cdot N|+4B|W\cdot N|+(1+6B)|HT|/s .
```
For this inequality write $T=aR+bN$ with $R$ unit perpendicular to $N$, and complete to the orthonormal frame $N,R,e$. Then $`|L_e|\le2(|W_N|+|W_R|)`$, using $L\cdot W=0$ when $`|W_e|\ge1/2`$ and $`|L|\le1`$ otherwise. Bound $`1/2\le L\cdot V\le |V_N|+|V_R|+B|L_e|`$, multiply by $a$, and use $`|W\cdot T|\le2|HT|/s`$, $`|V\cdot T|\le(1+2B)|HT|/s`$. Thus $HT$ has direction close to one of the same two perpendiculars. [Lean factorization](Voronoi/Exponent/Hessian.lean) · [Lean lower bound](Voronoi/Exponent/Independence.lean)

Let $e$ be a unit perpendicular to $T,N$. In the tube
```math
     Z=tT+yN+xe,\qquad |x|,|y|\le\omega t ,                            \tag{20}
```
on the extended run, the preceding estimates give
```math
 \begin{split}
       |\nabla G|&\ge c(p+st),\\
       \nabla G/|\nabla G|&\text{ is close to a fixed sign of }e,\\
       |G(Y_0+tT)|&\le \xi_1(p+st)t.
 \end{split}                                                          \tag{21}
```
To check these assertions, write $Z=t(T+E)$, where $`|E|\le2\omega`$. Write $L(t)=g$ in the first regime and $L(t)=tHT$ in the second. Its norm is comparable to $p+st$ and its direction is fixed on the run. Suppose that the errors in alignment to $N$, the direction errors at the actual witnesses, and $`d_*/t`$ are all at most $\xi$. The normal components of $L(t)$ are $`O(\xi)|L(t)|`$ by (16)–(19) and the symmetric product. Also
```math
  \nabla G(Y_0+Z)=L(t)+O(\xi+\omega)|L(t)|,
```
by the norm bound on $H$ and (19). Use
```math
 2G(Y_0+Z)=2G(Y_0)+(g+\nabla G(Y_0+Z))\cdot Z.
```
At either outer witness the right side is $`m t L(t)\cdot T + O(\xi)t|L(t)|`$, where $m=2$ in the first regime and $m=1$ in the second. Opposite signs at their own radii imply $`|L(t)\cdot T|=O(\xi)|L(t)|`$ throughout. The component perpendicular to $e$ is therefore small. The value estimate follows by the same calculation at $Z=tT$.

Thus one can first choose the desired direction error and then a small $\omega$. For any $`\xi_1\ll\omega`$, take the accuracy in (19), the angular and inner errors sufficiently small, and the gap sufficiently large. Constants can depend on the fixed upper and lower bounds of the test. [Lean comparison polynomial](Voronoi/Exponent/LocalGap.lean) · [Lean tube estimates](Voronoi/Exponent/Tube.lean) · [Lean order and precision](Voronoi/Exponent/LocalOrder.lean)

### 5.3. Exclusion in the two cases

In the separated case test for each edge a strict win on the test labels at $`Y_0+tT+Z'`$ with $`Z'\perp T,\ |Z'|\le\omega' t`$, for $\omega'\ll\omega$. Actual witnesses meet this test somewhere in $`[L/2,2U]`$ of each retained annulus when their direction mesh is sufficiently fine. Choose a common $t$ by Section 2. At every selected point the enlarged form of (21) applies on both sides, with $\beta=0$ and error vector $Z'/t$.

Here are quantitative details. Put $`Q_1-Q_2=rM`$ with $M$ unit, and complete $M,T$ to an orthonormal frame $M,T,V$. Let $`\epsilon_0>0`$ satisfy $`6\epsilon_0\le |M\cdot N_J|`$ for both sides. Orient each side's $e$ so $e\cdot V\ge0$. Then $`e\cdot V\ge3\epsilon_0`$. Indeed $`e\cdot T=e\cdot N_J=0`$. If $`|e\cdot M|\ge1/2`$, the expansion in this frame gives $`|M\cdot N_J|/2\le e\cdot V`$, and otherwise $`e\cdot V>1/2`$.

Make the gradient errors about $`Q_J`$ on each side at most $\delta$ where $`2\delta\le r\epsilon_0`$, by restricting the box and outer radii. For a secant $Z=Y'-Y$ between two selected points, the increment of each maximum differs from $`Q_J\cdot Z`$ by at most $`\delta |Z|`$. This follows by using the maximizer at $Y$ for the lower bound and at $Y'$ for the upper bound. Individual increments are given exactly by the average of the two gradients dotted with $Z$. Equality of the two maxima at each point gives $`|M\cdot Z|\le\epsilon_0 |Z|`$. Since $T\cdot Z=0$, taking $V\cdot Z\ge0$ gives
```math
  e\cdot Z\ge (e\cdot V)|Z| - 2|M\cdot Z|\ge\epsilon_0 |Z|.
```
For each same-side comparison use (21) with error below $`\epsilon_0`$ in units of the absolute transverse component of $L(t)$. The gradients at both endpoints dotted with $Z\ne0$ then have the same strict sign, fixed over increasing secants. The exact increment formula gives strict monotonicity on the selected points in the order of $V$-coordinate. Apply Section 3.2. [Lean plane estimates](Voronoi/Exponent/Planes.lean) · [Endpoint comparisons](Voronoi/Exponent/LocalSecants.lean) · [Separated test](Voronoi/Exponent/Separated.lean)

In the close case all test labels have one strict order by $`Q_i\cdot e`$ in the tube by (21). Use $t$ in (20) and test for strict witnesses with $`|x|,|y|\le\omega't`$, $\omega'\ll\omega$. Because $`|N\times T|`$ is bounded below, the inverse of the coordinate frame $T,N,e$ has bounded norm. Thus each annular witness meets this test for some $`t\in[L/2,2U]`$ when its direction error is sufficiently small. Use Section 5.2 to find two consecutive such intervals with their entire span avoiding the cuts for every edge. The predicate holds throughout that span. With the gaps chosen large we can take continuous selections on $`[t_0/2,2t_0]`$ inside it by Section 2. Restrict to $`|t-t_0|\le t_0/2`$ and use the square $`|x|,|y|\le w=\omega t_0/4`$. It is within (20) and the selections are strictly inside.

For clarity, fix a bound $B\ge1$ for the lengths of the $`v_i`$, the reciprocals of the lengths of the reference residuals $`A_i(Y_0)`$, and $`1/|N\times T|`$. Enlarge $B$ if necessary. At each $t$, orient each comparison positively in the order. The proof of (21) gives a scale $`l=l(t)>0`$ such that throughout this square
```math
  |\nabla G-l e|\le\delta l,\qquad |G(Y_0+tT)|\le l\omega t/32 .
```
Indeed use the $e$-component of $L(t)$ for $l$, first taking $\delta$ small, then $\omega\le1$ small, and finally the other errors sufficiently small. For $\delta\le1/8$, the departure from $l x$ due to the gradient error is at most $2\delta l w$ and the center term is at most $l w/4$. Thus the middle gap for alternating edges as in Section 3.3 has strict opposite signs at $x=\pm w$, and every comparison has positive derivative in the indicated order.

The physical differences are acute as required by (8). Indeed $`|Pe|`$ has a uniform positive lower bound by hypothesis. Choose $`4\delta\le |Pe|`$. Applying $P$ to the scaled gradients then gives errors of at most a quarter of the corresponding leading lengths. The two comparisons at either outside tie have the same sign toward $e$, so their physical differences have positive scalar product.

Finally $`A_b+A_c`$ differs from a multiple of $N$ of size at least $2/B$ by at most $1/(4B^2)$. To see this, arrange $`|A_i(Y_0)-r_i'N|\le\xi`$ with $`r_i'\ge1/B`$, and use $`|A_i(Y_0+Z)-A_i(Y_0)|\le(1+B^2)|Z|`$ for $`|Z|\le3t_0`$. We can make $`2\xi+6(1+B^2)t_0\le 1/(4B^2)`$. Write $T=aR+b'N$ with $R$ unit perpendicular to $N$ and $a\ge1/B$. Then $`|\dot t|\le1/(4B)`$ by projection onto $R$, and $\dot y\ge1/B$ by projection onto $N$ and subtraction of $b'\dot t$. Since $`2w/(4B)<t_0/(2B)`$, Section 3.3 gives the contradiction. [Lean side signs](Voronoi/Exponent/LocalStrip.lean) · [Physical angles](Voronoi/Exponent/LocalAcute.lean) · [Orientation](Voronoi/Exponent/LocalOrientation.lean) · [Flow bounds](Voronoi/Exponent/LocalSpeed.lean) · [Exclusion](Voronoi/Exponent/LocalExclusion.lean)

The combined [Lean close test](Voronoi/Exponent/LocalTest.lean) starts with weak inner wins of each label, strict outer wins of each edge in the indicated narrow cones, the numerical bounds above, and a finite cut set for the selections. It proves exclusion of the model from Section 2. In particular it allows the four [witnesses for a comparison](Voronoi/Exponent/LocalWitness.lean) to be at different locations. The [semialgebraic bound for the cut set](Voronoi/Exponent/SingleTests.lean) and the [preliminary grouping](Voronoi/Exponent/OneChart.lean) are separate lemmas.

**Witnesses near a short arc.** We record a useful consequence. Under the same reference conditions let $T$ be the unit direction of $U$ where $`0<c\le |U|\le C`$. Suppose every tested edge has strict witnesses within $\sigma$ of each of the points
```math
                 Y_0+hU+h^2W,\qquad |W|\le C ,
```
for a finite list of small positive $h$'s, and also within $\sigma$ of $`Y_0`$. Then $`J_q`$ is impossible for a suitable such list and sufficiently small $`\sigma>0`$. Indeed, first choose the number of annuli, the gaps and tolerances in the local test. Take $h$'s in geometric progression, with ratio sufficiently large and largest term sufficiently small. The displacements differ from $hU$ by at most $C h^2+\sigma$. Taking $\sigma$ small compared to the smallest $h$ gives the desired directions, annuli and inner bounds. In particular the entire list can be fixed using just the graph size and the uniform margins in the test. This also applies if the inner parameter is positive and its displacement is at most $\sigma$. [Lean sampling](Voronoi/Exponent/ArcScales.lean) · [Close test](Voronoi/Exponent/ArcClose.lean) · [Separated test with uniform tolerances](Voronoi/Exponent/ShortArc.lean)

### 5.4. One band in both scales

Here is a useful sufficient condition for applying the test to every projection. Given the chart of Section 5.1, assume that at the marks, for every supporting label,
```math
 |Y|,\ |Q_i-B|,\ |v_i|,\ |A_i|\le C,\qquad
 |A_i|,\ d_X/D\ge 1/C,\qquad D=1\ \text{or}\ |A_{i,z}|\ge 1/C.           \tag{22}
```
The common vector $B$ may have arbitrary size. For example, take $D=1,\ B=0$ when the centers and radii are bounded and $`d_X`$ is bounded below. The triangle inequality gives $`r_X\ge d_X/2`$.

Use the spatial tree on $Y$. At each step record a small box for the unit displacement from the node reference point, and boxes for $`Q_i-B,A_i`$ by role at the chosen mark. Retain many annuli with a single common code as in Section 2. Reserve the first (smallest) one for the inner witnesses, choosing one of them as the new base $`Y_0`$. The inner displacements are at most twice the first upper radius. Reserve also the last annulus. Its lower radius is at most $2C$, so all intervening upper radii are as small as desired by increasing the gaps. A displacement of length $t$ from the old reference in one of these annuli now has the form $`tT_0+O(\delta t)`$ for one unit direction $`T_0`$, with arbitrarily small $\delta$, by the direction code and the gaps.

The following secant estimate allows either winning label to change. Write $p(Y)$ for the maximum scaled score, and $`Q_a(Y)`$ for the winning gradient of role $a$ at a mark. At any two of these marks, convexity gives, for every $a,b$,
```math
 (Y'-Y)\cdot Q_a(Y)\ \le\ p(Y')-p(Y)\ \le\ (Y'-Y)\cdot Q_b(Y').
```
If the gradient boxes have diameter $\delta$, exchange the roles to get
```math
 |(Y'-Y)\cdot (Q_a(Y)-Q_b(Y))|\le\delta |Y'-Y|.
```
For a chord $`M=Q_a(Y_0)-Q_b(Y_0)`$ with $`|PM|\ge\gamma>0`$, any one outer mark therefore gives $`|T_0\cdot M|/|M|=O(\delta(1+1/\gamma))`$. Normalize the projection of $`T_0`$ onto $M^\perp$ to obtain the exact direction $T$. By (16) and $`|M|\le2C`$, each endpoint residual direction has absolute component at least $\gamma^2/(4C^2)$ along $`M/|M|`$. At the base every tested label has gradient and residual close to those of its role there, by its inner witness, the boxes and bounded derivatives.

If the tested pair at the base has $`|PM|\ge c_*`$, use the separated case with this chord. Otherwise choose a chord from its first foot to another supporter at distance at least $`d_X/2`$, possible by the diameter. Now $\gamma=1/(2C)$ works. The first residual makes an angle bounded away from parallelism with $T$ by the margin just proved, and $`|Pe|`$ has a positive lower bound by (22) and the inequality after (17). For the tested pair $a,b$ at the base we have $`|A_a-A_b|=|P^2(Q_a-Q_b)|\le c_*`$. Use the close case. Choose $`c_*`$ sufficiently small for this case first, and then the mesh and gaps for both cases.

This gives the required graph exclusions. Leaves at a single chart point have one mark by invertibility. The same exclusion applies to selected witnesses satisfying (22) in separated chart annuli about any point of norm $\le C$, with the same codes. This version will be useful in Section 8. [Lean secants](Voronoi/Exponent/ChartContacts.lean) · [Direction correction](Voronoi/Exponent/CorrectDirection.lean) · [Both cases](Voronoi/Exponent/ChartTest.lean) · [Counting in one chart](Voronoi/Exponent/OneChart.lean)


## 6. A common origin and direction

**Reduction to (26).** We now start with all the marks of Section 1. We will finish some pairs by the preceding tests and pass the rest to groups with one origin and one vertical direction. In such a group the horizontal distances and line offsets at a mark are $`O(d_X)`$, while the center height is comparable to $`r_X`$. These estimates are relative to each mark's **own** diameter and radius. No partition by their ratio is needed. The first grouping below is used twice, once on points and once on directions.

We first group positions of different widths. Given $M$ records with positions $x$ in fixed Euclidean dimension and widths $`a_x>0`$, repeated positions allowed, split into $O(\log(2M))$ classes of disjoint groups. A group has a representative $`c_G`$ at a minimum-width record in the group. Within each class we can achieve
```math
 \begin{split}
   |x-c_G|&\le C a_x\qquad (x\in G),\\
   a_x&\le C |c_G-c_H|,\qquad
       |x-c_G|\le |c_G-c_H|/100 \qquad(x\in G,\ G\ne H).
 \end{split}                                                          \tag{23}
```

Here is a proof with $C=4$. Count records in the closed ball of radius $`a_x`$ at $x$, including the record itself. Split by the power of two $m$ for which the count belongs to $`[m,2m)`$. In one such class let $`s_x`$ be the distance to the $2m$-th record in the **entire** set. If there are too few records use a common number larger than all the widths. In either case $`s_x>a_x`$, the open ball of radius $`s_x`$ contains fewer than $2m$ records, and $`s_x`$ is 1-Lipschitz in the position, by the triangle inequality.

Choose a remaining record $y$ of minimum width. Remove all remaining records within $`s_y/1000`$ of $y$, as a group represented by $y$, and repeat. If $x$ was removed with $y$, then $`|x-y|\le2a_x`$. Indeed, if this failed then $`a_y\le a_x<s_y/2000`$. The two closed balls of the original widths would be disjoint, both inside the open ball of radius $`s_y`$ about $y$, contradicting the counts.

Any two representatives $y,z$ have separation at least $`\max(s_y,s_z)/2000`$, by the removal rule and the Lipschitz bound. Join them if their separation is smaller than $`\max(s_y,s_z)/2`$. The neighbors of $y$ have $`s_z\ge s_y/2`$, lie within $`s_y`$ of $y$ and are mutually separated by at least $`s_y/4000`$. Packing gives bounded degree. Refine the class by a greedy coloring of the representatives. If $x$ has representative $y$ and $z$ is another representative of its color, then $`s_y\le2|y-z|`$, so $`|x-y|\le |y-z|/500`$ and $`a_x<s_x\le s_y+|x-y|\le4|y-z|`$. This proves (23) without any restriction on the ratio of widths.

### 6.1. Positions

Apply (23) to the foot of the first role with width $`100 d_X`$. In each class apply a spatial tree to the representatives, with the groups as terminal objects. At a nonsingleton storage node choose one representative as origin. For a selected outer occurrence with its representative at distance $l$ from this origin, every foot has norm between $l/2$ and $2l$ by (23) and the definition of diameter. Section 3.1 applies. In a terminal group translate by its representative, obtaining
```math
                              |q_i(X)|\le C_0 d_X                       \tag{24}
```
for all supporters with $`C_0=201`$, since the first role is within twice its width of the representative. [Lean grouping proof](Voronoi/Exponent/Grouping.lean) · [Passage to all supporters](Voronoi/Exponent/GroupLink.lean) · [Change of origin](Voronoi/Exponent/ChangeUnits.lean) · [Whole position stage](Voronoi/Exponent/Positions.lean)

### 6.2. Diameters at least a fixed fraction of radius

For any fixed $`\tau>0`$ we can finish all marks with $`d_X\ge\tau r_X`$ at this stage. By (24), $`|X|/d_X\le C_0+1/\tau`$. Use a finite mesh to put all vectors $`X/d_X`$ of each class within distance strictly less than $1/16$ of one another. At two marks $X,Y$, for any supporting feet $Q$ at $X$ and $S$ at $Y$, maximizing the score of a fixed physical point divided by $`d_X,d_Y`$ respectively gives
```math
             (X/d_X-Y/d_Y)\cdot(Q-S)
                \ \ge\ \tfrac12(1/d_X-1/d_Y)(|Q|^2-|S|^2).             \tag{25}
```
If $`d_Y\ge2d_X`$, take $`|Q|\ge d_X/2`$. Every foot $S$ at $Y$ has norm greater than $`d_X/4`$. Otherwise division by $`|Q|+|S|`$ forces $`|X/d_X-Y/d_Y|\ge1/16`$, a contradiction.

Use the ordered tree on dyadic $d$-bands with successive blocks separated by factors strictly greater than $`804=4C_0`$. Retain every other block. For a mark in a retained block and a mark in the next retained block, use any mark in the intervening block. A quarter of its diameter strictly exceeds every earlier foot norm by (24), and is strictly less than every later foot norm by (25). This proves the hypothesis of Section 3.1. In a terminal band, $r,d$ are within fixed factors and the centers are in a bounded region in the corresponding units. Use Section 5.4. This proves the fixed-cutoff count for every $`\tau>0`$, with no asserted uniformity in $\tau$. [Lean intervening block](Voronoi/Exponent/Advance.lean) · [Diameter stage](Voronoi/Exponent/LargeDiameter.lean)

### 6.3. Normals

For the remaining marks we can take $`d_X/r_X`$ below any sufficiently small fixed constant. Split by a small mesh on the first role's unit residual. Apply (23) to these unit residuals with widths $`M_1 d_X/r_X`$ for a large fixed $`M_1`$ and use a spatial tree on the representatives in each class. At a nonsingleton storage node use one representative as $N$. At a selected occurrence whose representative has distance $l$ from $N$, every unit residual has distance between $0.9l$ and $1.1l$ from $N$, by (23) and the bound $`d_X/r_X`$ on their differences. Also
```math
                     |q_i(X)|/r_X\le C C_0 l/M_1 .
```
Explicitly, take $`M_1\ge100`$, $`M_1\delta'\ge32 C_0`$ and $`0<\delta'\le1`$, so that the last ratio is at most $\delta' l/8$. For $l\le1/4$ each such unit residual has positive vertical component. Its horizontal projection has length at least half the distance to $N$, by the unit norm identity. Adding $`q_i/r_X`$, we get, in $X=(w,z)$ relative to $N$,
```math
         r_X/2\le z\le 2 r_X,\qquad
         r_X l/4\le |w|\le 2r_X l,\qquad l/8\le |w|/z\le 4l .
```
This gives (9) when the initial normal mesh is sufficiently small. The angular test in Section 4 works with the prescribed rank split and codes. This finishes the normal tree.

In a terminal group use the representative as vertical and keep the origin of (24). For a fixed $C$ we now have
```math
 \begin{split}
 X=(w_X,z_X),\quad z_X&>0,\quad |z_X/r_X-1|\le C d_X/r_X,\qquad
             |w_X|\le C d_X,\\
 |q_i|,|p_i|&\le C d_X,\quad |u_{i,z}|\le C d_X/z_X,\qquad
                       |p_{i,z}-p_{j,z}|\le C d_X^2/z_X
 \end{split}                                                          \tag{26}
```
for winners. Indeed $`|X-q_i-r_X N|\le(2M_1+1)d_X`$, so $`|X-r_X N|\le (2M_1+202)d_X`$. Take the cap on $`d_X/r_X`$ small enough to ensure $`z_X\ge r_X/2`$. The station satisfies $`|u_i\cdot X|\le|q_i|`$, giving $`z_X |u_{i,z}|\le |q_i|+|w_X|`$. The last bound in (26) follows from (2) at the two winners by moving the horizontal inner products and squared terms to the other side. The constant in (26) is independent of any further shrinkage of the cap. [Lean angle estimates](Voronoi/Exponent/NormalGroups.lean) · [Simultaneous localization](Voronoi/Exponent/Localized.lean) · [Reduction through this stage](Voronoi/Exponent/NormalStage.lean)

The remaining stages use diameter or height bands. The following two sections establish their terminal counts. In Section 9 we prove that the costs of reaching them sum as in (6).


## 7. A terminal diameter band

**Fixed diameter lemma.** After (26), marks whose diameters lie in one dyadic band can be handled by the rules of Section 2, however far apart their heights are. Order the heights. A final height band fixes both scales and leads to (22). For storage before the end, we will use a later occurrence of a label to show that the earlier center is displaced horizontally from its foot. This makes a short vertical motion transverse to the residuals, as needed in Section 5.

Use units $`1\le d_X\le2`$ in (26) and fix $K\ge1$ such that $`|w_X|,|q_i(X)|\le K`$ and $`|u_{i,z}|\le K/z_X`$ at each marked contact. Require $`z_X\ge2K`$. Use an ordered tree on the dyadic bands of $`\rho=z_X`$.

**An earlier residual.** Suppose a supporting label $i$ at $X$ wins again at $Y$, with $`z_Y\ge200K^2 z_X`$. Then
```math
                        |w_X-q_{i,h}(X)|\ge c_1:=1/8 .
```
Indeed put $`P=q_i(X)`$ and take a supporting foot $P+D$ at $X$ with $`|D|\ge1/2`$. If the horizontal residual is at most $1/8$, then
```math
      (z_X-P_z)D_z\ge |D|^2/2-|D|/8\ge 1/16
```
by $`(X-P)\cdot D=|D|^2/2`$. Thus $`z_XD_z\ge1/32`$. At $Y$ the score of the point $P+D$ is at most the winning score of $i$, which exceeds the score of $P$ by $`|q_i(Y)-P|^2/2\le2K^2`$. Hence $Y\cdot D\le3K^2$, and $`z_YD_z\le5K^2`$ since $`|w_Y|\le K,\ |D|\le2K`$. This contradicts the height separation. [Lean residual estimate](Voronoi/Exponent/TallResidual.lean)

Record small boxes for $w$ and the two horizontal feet by role. In a proposed $`J_q`$ reserve the last of the selected blocks, and let $H$ be the smallest height in it. All earlier witnesses have both horizontal residual lengths at least $`c_1`$ by the preceding estimate, and every test label has $`|u_{i,z}|\le K/H`$. At a win $Y$ of label $i$ in the reserved block, drop label $j$'s nonnegative square in (2). Since $`|u_i\cdot Y|\le K`$, this gives $`z_Y(p_{j,z}-p_{i,z})\le 3K^2`$. Interchanging labels and using a win of $j$ gives $`|p_{j,z}-p_{i,z}|\le 3K^2/H`$. Fix one $`p_{i,z}`$ as $`z_*`$. At **every** $X$ with $`|w|\le K,\ 0\le \rho\le H`$, every test line has station at most $2K$ in absolute value. Thus
```math
               |q_{i,z}(X)-z_*|\le 5K^2/H,\qquad |q_i(X)|\le 3K .
```
[Lean high-block estimate](Voronoi/Exponent/HighBlock.lean)

### 7.1. A common height interval

At height $\rho$ ask for strict witnesses of the edges on the test labels, keeping the same boxes, bounds $K$ and lower bounds $`c_1`$. These are bounded-format tests. In each earlier block every edge passes somewhere. Section 2 gives an interval $`[l,l+A]`$ throughout which every edge passes, with $l/A$ and $A/H$ as small as desired. Indeed enlarge each earlier block range $`[l,u]`$ to $`[l,Mu]`$ with $M$ arbitrarily large and fixed. Take the block gaps large enough that these intervals are disjoint and $Mu/H$ is as small as needed. One enlarged interval misses all cuts. Taking $A=Mu-l$ also makes $A$ arbitrarily large.

Here is the form of the change of coordinates that we also use in Section 10. For horizontal scale $`0<B\le A`$, translate the vertical coordinate by $`-z_*`$, change the unit of length to $A$ and apply Section 5 with $D=B/A$. With the right sides expressed in original units,
```math
 \begin{split}
 Y&=(w/B,(\rho-z_*)/A),\qquad v_i=(u_{i,h}, A u_{i,z}/B),\\
 Q_i&=(q_{i,h}/B,A(q_{i,z}-z_*)/B^2),\qquad
 A_i=((w-q_{i,h})/B,(\rho-q_{i,z})/A).
 \end{split}                                                           \tag{27}
```
In this application take $B=1$. Take a witness $`X_*=(w_*,l)`$ of one edge and set $`Y_0=(w_*,(l-z_*)/A)`$, $T$ vertical upward. For $0\le h\le1$ each edge has a witness within the mesh of $`Y_0+hT`$ at $\rho=l+hA$.

### 7.2. The reference directions

Let $`P_1,P_2`$ be the horizontal feet at $`X_*`$ of the chosen edge. The $`v_i`$'s are bounded by the last-block tilt estimate. Each tested label $i$ of role $J$ has a win at height $l$ within the mesh of $`X_*`$, with horizontal foot within the mesh of $`P_J`$. Projection onto a line is nonexpansive. Thus its horizontal foot at $`X_*`$ is within twice the mesh of $`P_J`$. The vertical bounds above and (27) give
```math
             Q_i(Y_0)=(P_J,0)+O(\sigma),\qquad
             A_i(Y_0)=(w_*-P_J,0)+O(\sigma),                           \tag{28}
```
where $\sigma$ is the sum of the mesh size, $l/A,A/H$ and $1/A$. Both $`|w_*-P_J|`$ are at least $`c_1`$ at this chosen witness. Use just its chord for the following split.

If $`|P_1-P_2|\le\gamma`$ for a small fixed $`\gamma>0`$, take the horizontal direction $N$ of $`w_*-P_1`$. The other direction is within $`O(\gamma/c_1)`$ of it. Here $PT=T D$ and the perpendicular $e$ is horizontal, so $`|Pe|=1`$. Otherwise take $E$ normal to $`(P_1-P_2,0)`$, which has length at least $\gamma$. The scalar products of that vector with the two reference residuals are $`-|P_1-P_2|^2/2+O(\sigma^2)`$ and $`+|P_1-P_2|^2/2+O(\sigma^2)`$ by (16) at the common witness. Indeed the vertical components of both the scaled gradient difference and the scaled residual are $O(\sigma)$ there, and the original vertical chord is $O(1/H)$. Thus both directions have the required margins and $T\in E$.

Choose $\gamma$ sufficiently small for the close case first. Apply the short arc consequence of Section 5.3 with $U=T,W=0$ in each case. The finite lists and all tolerances can now be fixed before taking the mesh and ratios sufficiently small. This excludes the graph. [Lean projection and vertical bounds](Voronoi/Exponent/LowBase.lean) · [Angles](Voronoi/Exponent/LowAngle.lean) · [Uniform choice](Voronoi/Exponent/TallPrecision.lean) · [From the blocks to an order or a leaf](Voronoi/Exponent/TallBlocks.lean) · [Diameter stage given the cut bounds and the two-scale terminal](Voronoi/Exponent/TallTest.lean)

In a terminal height band $H\le z\le2H$, we have $H\ge K$ for any nonempty family. The same offset estimate as for the reserved block gives $`|p_{i,z}-z_*|\le3K^2/H`$ for all winning labels, using any one winning perpendicular offset to define $`z_*`$. At a win the station has absolute value at most $K$, so $`|q_{i,z}-z_*|\le4K^2/H`$. Divide all lengths by $H$ and take $D=1/H$ in Section 5.1. Then $Y=(w,z/H)$, $`Q_i=(q_{i,h},H q_{i,z})`$ in terms of the old coordinates. Thus (22) holds with $`B=(0,0,H z_*)`$, using $`(z-q_{i,z})/H\ge 1/2`$ by $z\ge2K$. This finishes the diameter-band stage. [Lean thin chart](Voronoi/Exponent/ThinContacts.lean) · [Terminal case](Voronoi/Exponent/TallTerminal.lean)


## 8. A terminal height band with a near foot

**Fixed height lemma.** Suppose instead that the heights lie in one dyadic band, the center is close to the vertical axis and some foot is close to the origin, both on the scale of the diameter. We show that this also suffices to finish by Section 2. A spatial tree now uses only the horizontal coordinates. We must control the height variation lost in this projection and allow the two tested feet to be of very different sizes. These are the two issues addressed below.

For this stage we will need only the following case of (26), normalized to $`1\le z_X\le2`$. For any sufficiently small fixed $`\alpha>0`$, suppose $`|w_X|`$ and the norm of one designated foot are at most $`c\alpha d_X`$ with a sufficiently small absolute $`c>0`$. There is no restriction on the ratios of the diameters at different marks.

### 8.1. Height control

Put the origin at the designated foot of a mark of minimum diameter in the band and the vertical along its positive residual. These changes have sizes $`O(c\alpha\min d_X)`$ by the hypothesis. Tilt the vertical by an arbitrarily small further amount to give distinct horizontal projections of all marks, possible for a finite set of distinct points. Choose this tilt smaller than $`c\alpha\min d_X`$ and so small that the horizontal displacement $`|w_{\rm ref}|`$ of the reference center in the resulting coordinates is smaller than every nonzero distance of a line from the new origin. In the new coordinates
```math
  \tfrac12\le z\le3,\qquad
  |w|,|q_{\rm near}|\le\alpha d_X,\quad
  0\le P_X\le C\alpha^2 d_X^2,\quad |q_{{\rm near},z}|\le C\alpha^2 d_X^2 .
                                                                         \tag{29}
```
Indeed zero is a site point, and the reference sphere passes through it. Hence $`z_{\rm ref} Q_z\le |Q|^2/2-w_{\rm ref}\cdot Q_h`$ at every site point $Q$. Applying this to the near foot and using (2) gives the upper bounds in (29), since $`|w_{\rm ref}|=O(c\alpha\min d_X)`$. The lower altitude bound follows from $`P_X\ge0`$. Since
```math
                 zQ_z=P_X+|Q|^2/2-w\cdot Q_h
```
for a winner, at every mark there is a foot $Q$ of norm $`\asymp d_X`$ and altitude $`\asymp d_X^2`$, using $`|Q|\ge d_X/2`$. For $`z_Y\ge z_X`$, if **some** foot $H$ at $Y$ has $`|H|\le c_2d_X`$ and $`|H_z|\le c_2 d_X^2`$ for a sufficiently small absolute $`c_2`$, then
```math
                    z_Y-z_X\le C |w_Y-w_X|/d_X .                       \tag{30}
```
In fact $`(Y-X)\cdot Q\le P_Y-P_X\le (Y-X)\cdot H`$ by testing the fixed physical points. This is the only use of the far label when it is absent from the test graph. [Lean normalization](Voronoi/Exponent/PrepareHeight.lean) · [Reference sphere](Voronoi/Exponent/PowerBand.lean) · [Height comparison](Voronoi/Exponent/HeightControl.lean)

Use the spatial tree in $w$. At a storage node choose a reference $`w_0`$ in the node of diameter $`d_*`$, and write
```math
            b_i=|p_i|+|u_{i,z}|,\qquad c_i=\max(b_i,|w_0|,d_*).
```
At any win $`|q_i|\le(1+\alpha)d_X`$, and $`|u_i\cdot X|\le |q_i|`$ gives $`|u_{i,z}|\le 2(|q_i|+|w|)`$. Thus $`b_i\le 8d_X`$. For the test labels,
```math
                     |p_{i,z}|\le C c_i^2 .                             \tag{31}
```
For the upper bound apply the reference sphere to $`p_i`$, using the tilt choice, with $`p_i=0`$ immediate. At an inner win $`|w|\le 2c_i`$, so $`|q_i|=O(c_i)`$ by the foot formula. The inequality $`P_X\ge0`$ gives $`q_{i,z}\ge-Cc_i^2`$, implying the other bound on $`p_{i,z}`$. In particular wherever $`|w|=O(c_i)`$ and $z$ remains bounded, $`|q_i|=O(c_i),\ |q_{i,z}|=O(c_i^2)`$.

### 8.2. The size split

Use two lists of separated annuli, the first closer to $`w_0`$ than the second. Take a small $`\zeta>0`$. For each pair test whether $`\max(c_i,c_j)\ge U/\zeta`$ for **every** annulus on the first list. If the test fails even once, use the second list. For these pairs on every annulus of that list both $`c_i,c_j`$ are at most $\xi L$, with $\xi$ as small as desired by increasing the gaps after fixing $\zeta$.

In this second case write $`l=|w-w_0|`$. At an occurrence $`l/2\le |w|\le 2l`$. Both feet are $O(l)$ by the station formula. Their squared norms differ by $O(\xi l^2)$, since $`F_i=X\cdot p_i+|q_i|^2/2-|p_i|^2`$, $`|p_i|,|p_j|\le\xi l`$ and (31) controls the vertical terms. Let $\delta\le1$ be the smallness threshold of Section 4. If one foot exceeds $`\delta |w|`$, both have norm at least $\delta l/4$ by choosing $\xi$ small. Use a flag for this case and apply Section 3.1 to many such annuli. Otherwise both feet are small enough for Section 4, since $l/6\le\beta\le4l$ and $`2\alpha\max d_X\le\delta`$. Use that section's rank split and codes when needed. [Lean two small costs](Voronoi/Exponent/SmallCosts.lean) · [Both tests](Voronoi/Exponent/SmallCover.lean)

For the remaining pairs orient each edge $ij$ so $`c_i\le c_j`$, separating the two possible role orders. Then $`c_j\ge U/\zeta`$ for every annulus on the first list. Partition by the word of direction boxes of $`w-w_0`$ on this list. Pass to sufficiently many annuli with one common direction, keeping enough for either argument below.

**Use the largest neighbor.** For each smaller endpoint $i$ let $`m_i`$ be the largest $`c_k`$ over its neighbors in this class. Fix a small $\eta\le1/2$ and a large $`C_4`$. Separate the edges satisfying
```math
                       c_i\le\eta c_j,\qquad C_4 c_j\le m_i .          \tag{32}
```
Every other edge goes to the dyadic band of $`c_j`$. This costs a bounded number of bands per label. Indeed a larger endpoint pays for just its own band. For a smaller endpoint we have either $`c_i\le c_j<c_i/\eta`$ or $`m_i/C_4<c_j\le m_i`$. Section 8.3 handles each band, with no lower bound on the smaller size.

Section 8.4 proves that at most **two** edges satisfying (32) meet any one larger endpoint. Numbering them at that endpoint splits them into two forests of stars. The extra neighbor of size $`m_i`$ will let us prove this without making a comparison between two large labels of similar sizes. [Lean size split](Voronoi/Exponent/CostRank.lean) · [Last band](Voronoi/Exponent/LastBand.lean) · [Spatial count](Voronoi/Exponent/CostTest.lean)

### 8.3. Larger endpoint in a fixed range

Write $`s_0`$ for the upper end of the band. Then $`\eta s_0\le c_j\le s_0`$ and $`c_i\le s_0`$. Only the larger endpoint needs a lower bound. On every selected annulus $`U\le\zeta c_j`$. With $\zeta\le1/2$, at any selected occurrence we have
```math
       d_X\ge \eta s_0/10,\qquad
       |q_a|\le 6s_0,\qquad |q_{a,z}|\le 35s_0^2\quad (a=i,j).         \tag{33}
```
Indeed $`d_*\le U<c_j`$. Use $`b_j\le 8d_X`$ or $`|w|\ge |w_0|-U`$. To see the other bounds explicitly, $`|p_{a,z}|\le 30c_a^2`$ in (31). The reference sphere gives $`p_{a,z}\le3|p_a|^2`$ using $`|w_{\rm ref}|\le |p_a|`$ for $`p_a\ne0`$. At the inner witness, $`|w|\le2c_a`$ gives station at most $`5c_a`$, foot norm at most $`6c_a`$, and hence $`q_{a,z}\ge-24c_a^2`$. This gives $`p_{a,z}\ge-29c_a^2`$. At any $`|w|\le2s_0,\ |z|\le3`$, the station bound $`5s_0`$ proves the other claims of (33), even for a tested label not winning there. [Lean cost estimates](Voronoi/Exponent/CostEstimates.lean)

Code whether $`d_X>L_0s_0`$ for a large fixed $`L_0`$, retaining many annuli of one type. Reserve the smallest as the inner witnesses, choosing one of them as the new base. These inner projections are within twice the first upper radius of one another.

For $`d_X>L_0s_0`$, compare any two selected marks. The tested foot at the higher mark satisfies (30) by (33), so
```math
             |z_Y-z_X|\le C |w_Y-w_X|/(L_0s_0).
```
Use Section 5 with $`D=M s_0`$ for a large fixed $M$, taking the cap on diameters small so $D\le1$. At the base the tested $`v_i`$'s are bounded by $2$, and the $`A_i`$'s have horizontal norm at most $8/M$ and vertical component at least $1/4$, by (33). Code the horizontal direction of $`w-w_0`$ on each step. The chart displacements are close to $l/D$ times a common horizontal unit vector, with relative errors $`O(M/L_0)`$ plus mesh and separation errors. Use the close case of Section 5, choosing $M$ sufficiently large first and then $`L_0`$ sufficiently large. [Lean motion](Voronoi/Exponent/WideMotion.lean) · [Graph](Voronoi/Exponent/WideGraph.lean)

For $`\eta s_0/10\le d_X\le L_0s_0`$ use the **designated near foot** at the higher mark in (30), taking $\alpha$ sufficiently small in terms of $`\eta,L_0`$. Now
```math
                 |z_Y-z_X|\le C_\eta |w_Y-w_X|/s_0 .
```
Take $`D=s_0`$ for every edge and every step. All contacts satisfy (22) with $B=0$ and fixed constants by (29), (33) and the winning power formula. In particular $`|q_{a,z}|\le5d_X^2`$ and $`|u_{a,z}|\le8d_X`$ for **every** supporter. Before coding in the chart, choose a single witness on the reserved innermost step from the entire class, with no reference to the proposed $`J_q`$. The distances from this point in the chart at all remaining steps are between $L/(2D)$ and $`C'_\eta U/D`$, by the height bound and the gaps. Use Section 5.4 with these enlarged annuli. Its direction boxes can be taken about that common point. [Lean bounded diameters](Voronoi/Exponent/BoundedRows.lean) · [Both ranges](Voronoi/Exponent/WideRule.lean)

### 8.4. At most two edges to a larger endpoint

Suppose three edges $`i_1j,i_2j,i_3j`$ satisfy (32). For each $`i=i_1,i_2,i_3`$ take also $`ik_i`$ with $`c_{k_i}=m_i`$. The three extra neighbors need not be distinct. Use only these six edges in this test, writing $I$ for the three smaller labels and $J$ for the larger ones, including $j$.

We will order six witnesses on a common slice by one coordinate $x$. The two wins of each $i$ must be consecutive in this order. Also every win of $`k_i`$ must be on the same side of all the wins of $j$. This is impossible. Take $i$ whose tie with $j$ is the middle of the three. Its other win can be neither before the first nor after the last, by consecutiveness. The second property forbids it to lie between them.

Put $`d=c_j`$ and let $`U_*`$ be the largest retained upper endpoint. We have
```math
      |w_0|,d_*,c_i\le\eta d\quad(i\in I),\qquad
                       c_j=b_j\ge d\ge U_*/\zeta\quad(j\in J).          \tag{34}
```
Use the original inner witnesses at the node. At original inner and outer witnesses $`|w|\le(\eta+\zeta)d`$ and $`d_X\ge c d`$, since a label in $J$ wins. The winning $I$ foot has norm $O((\eta+\zeta)d)$ and absolute altitude $O((\eta+\zeta)^2d^2)$ by (31) and the foot formula. Thus (30) gives
```math
                      |z_X-z_Y|\le C |w_X-w_Y|/d .                    \tag{35}
```
All heights are within $O(\zeta)$ of one inner height $`z_*`$.

At a witness of $j\in J$,
```math
                   |q_{j,h}|\asymp b_j,\qquad q_{j,z}\asymp b_j^2.     \tag{36}
```
Indeed $`|q_j|^2=|p_j|^2+(u_j\cdot X)^2\asymp b_j^2`$ since $z$ is bounded away from zero and $`|w|\ll b_j`$. The winning value is $O((\eta+\zeta)^2d^2)$ by its equal small endpoint's score. Use $`zq_{j,z}=P_X+|q_j|^2/2-w\cdot q_{j,h}`$, and then the small upper bound on all diameters.

At one inner witness $X^j$ of each $j\in J$ write $Q^j$ for its foot. Put $`\lambda_j=-Q^j_h/Q^j_z`$, so $`|\lambda_j|\asymp1/b_j`$. In addition to the inner and outer witnesses allow strict edge witnesses on the test labels with $`|w-w_0|\le\eta d`$ and $`|z-z_*|\le\eta`$, taking $\zeta$ sufficiently small compared with $\eta$ to include all the original witnesses. At all such positions (2) gives
```math
  |q_j-Q^j|=O(\eta b_j),\qquad |q_{j,z}-Q^j_z|=O(\eta b_j^2),
```
since the station changes by $`O(\eta d+\eta |u_{j,z}|)`$. For $I$ the bounds on the feet themselves are $O((\eta+\zeta)d)$ horizontally and $O((\eta+\zeta)^2d^2)$ vertically, by (31) and the foot formula.

Let $X,Y$ be any two allowed witnesses with large winners $j,k$ respectively, possibly equal. Write $`\Delta w=w_Y-w_X,\ \Delta z=z_Y-z_X,\ \nu=\eta+\zeta`$. Then
```math
 \lambda_k\cdot\Delta w-C\nu |\Delta w|/b_k
       \le \Delta z \le
 \lambda_j\cdot\Delta w+C\nu |\Delta w|/b_j .                           \tag{37}
```
Indeed if $i'\in I$ wins at $Y$, then $`(Y-X)\cdot(q_j(X)-q_{i'}(Y))\le0`$, by the two support inequalities on the test labels. The vertical component of the foot difference is at least $`c b_j^2`$, and its negative horizontal component divided by that vertical component differs from $`\lambda_j`$ by $`O(\nu/b_j)`$. This gives the upper bound. Interchange the witnesses for the lower bound. In particular $`|\Delta z|\le C|\Delta w|/d`$. This comparison uses only the actual wins. [Lean support bounds](Voronoi/Exponent/Height.lean) · [Component estimates](Voronoi/Exponent/HeightError.lean) · [Large feet](Voronoi/Exponent/ReferenceFoot.lean) · [Two allowed wins](Voronoi/Exponent/SidePressure.lean)

Write $T$ for a horizontal unit vector in the retained direction box. With horizontal $e\perp T$ write
```math
                w=w_0+tT+xe,\qquad |x|\le\omega t,                    \tag{38}
```
where $\omega$ is small and the direction mesh much smaller. At fixed $t$ different edges have different $x$'s, since $\Delta w=0$ forces $\Delta z=0$ by (37), and both winners are strict on their respective sides. It suffices to compare each two same-side labels **only where one of them wins**. Monotonicity there precludes a return to one label after an intervening win of the other.

**Selecting the slice.** Take a fixed $\tau$ sufficiently small compared with $\omega$, then $\eta$ sufficiently small compared with $\tau$. Use the chart of Section 5 with horizontal unit $`D_0=\tau d`$, vertical $N$ unchanged, centered at $`(w_0,z_*)`$. At parameter $t$ ask for a strict edge win with coordinate $`t/D_0`$ along $T$ and distance at most $`\omega t/D_0`$ from $`(t/D_0)T`$ in the chart. This implies (38). At $t=L$ this also implies both window bounds by $`U_*\le\zeta d`$ and $\zeta\ll\eta\tau$.

At the original outer win let $`r=|w-w_0|\in[L,U]`$. By (35) the vertical displacement is $`O((r+d_*)/d)=O(\tau r/D_0)`$. Hence the query is within $`(\omega/4)r/D_0`$ of $`(r/D_0)T`$ in this chart. Its coordinate along $T$ therefore witnesses the predicate for some $`t\in[L/2,2U]`$. On all annuli whose enlarged intervals avoid the bounded list of cuts from Section 2, the predicate passes for **every** edge at $t=L$. [Lean slice transfer](Voronoi/Exponent/SideSlice.lean) · [Common cut test](Voronoi/Exponent/SideSelection.lean)

**The three smaller labels.** In the chart with $`D=D_0`$, use an actual inner win of any edge as base. For the smaller labels, $`|v_i|`$ is bounded and $`A_i`$ at the base is within $O(\eta/\tau)$ of a positive multiple of $N$ bounded above and below, by (31) and (34). Between any two allowed witnesses, (37) gives
```math
                         D|\Delta z|\le C\tau|\Delta w|.
```
Thus we are in the setting of Section 5.2 with $T,N,e$ orthogonal. Indeed the original inner witnesses lie within $`O(d_*/D)`$ of the base. For an original outer witness take $`r=|w-w_0|`$, and for a selected one take $r=L$. The displacement in the chart is within $`O(\omega+\tau+d_*/L)\,r/D`$ of $(r/D)T$, by (38) and the height bound.

For each of the three comparisons use (19) on the candidate intervals $`[L/(2D), 2U/D]`$. Each comparison spoils at most one candidate. Choose an annulus avoiding these exceptions and the slice cuts. By (18)–(21), throughout the tube on this interval the gradient of each comparison is close in direction to a fixed sign of $e$. At $t=L$ a secant between two selected wins, divided by $\Delta x/D$, is within $O(\tau)$ of $e$. The comparison therefore varies strictly in one direction on the selected points in increasing order of $x$, by integration along their secants. This proves consecutiveness since a winning label beats the other two strictly. [Lean flat chart](Voronoi/Exponent/PlaneSmall.lean) · [Comparison](Voronoi/Exponent/PlanePair.lean)

**The larger labels.** We need compare only $j$ and $`k=k_i`$. Taking $`C_4`$ large gives $`|\lambda_j-\lambda_k|\ge c/b_j`$ by (36). For $X$ a win of $j$ and $Y$ a win of $k$, (37) implies
```math
    (\lambda_j-\lambda_k)\cdot\Delta w
              \ge -C\nu |\Delta w|/b_j .
```
Use an inner win of $j$ and an outer win of $k$, then an outer win of $j$ and an inner win of $k$. The respective unit displacements are close to $T$ and $-T$, so the slope difference has small relative component along $T$. Its component along $e$ dominates the error. At fixed $t$, $`\Delta w=\Delta x\,e`$, so only one sign of $\Delta x$ is possible. This proves the second property and the contradiction. [Lean different sizes](Voronoi/Exponent/PlaneSeparated.lean) · [Only the extremes are possible](Voronoi/Exponent/SideLeaf.lean) · [Six edges](Voronoi/Exponent/SideCodes.lean) · [Full test](Voronoi/Exponent/SideRule.lean)

To clarify the choices in Section 8, fix the margins in (36)–(37) and $`C_4`$ first. Fix the required direction accuracy in Section 5.2, then take $\omega,\tau,\eta$ successively small. In Section 8.3 then choose $`M,L_0`$, and $\alpha$ sufficiently small for (30) there. Take $\zeta$ sufficiently small for all the cases, and all remaining gaps, meshes and numbers of steps accordingly. All bounds are independent of diameters and of the spread in the input.


## 9. The two orders at arbitrary scales

**Choosing the order.** Every group left by Section 6 satisfies (26). We normally order by diameter, with Section 7 at a leaf. Only when the center is close to the axis and there is a foot near the origin do we switch to height, with Section 8 at a leaf. The task in either order is to exclude the graphs stored before a leaf. The extra foot in the next comparison is what makes this possible even on steps where a tested foot barely moves.

We now finish the count after (26). Put
```math
           a_X=d_X/z_X,\qquad V_X=w_X/z_X,\qquad \beta_X=|V_X| .
```
By Section 6.2 all $`a_X`$'s can be required sufficiently small. The common comparison of two original marks $X,Y$, with any supporting feet $Q$ at $X$ and $S$ at $Y$, is
```math
       (V_X-V_Y)\cdot(Q_h-S_h)\ \ge\
                 \tfrac12(1/z_X-1/z_Y)(|Q|^2-|S|^2).                   \tag{39}
```
As in (25), maximize the score of a fixed physical point divided by $`z_X`$ and by $`z_Y`$ respectively, and add. The two vertical terms cancel. The comparison may use a supporter outside the graph.

Fix a role with $`|Q|\ge d_X/2`$ by a bounded partition. Distinguish $`|w_X|\le c_0d_X`$ from $`|w_X|>c_0d_X`$, taking $`c_0>0`$ small enough for Section 8 and $`c_0\le10^{-4}`$. In each ordered tree below, use the common earlier sibling blocks of Section 2, thinning them in advance for large fixed gaps. In block $j$ use $`d_j^-,d_j^+`$ for the least and greatest $`d_X`$ of **all** marks in it. All flags using the preceding block refer to this preselected list, before any extraction by flags. Within a common class of flags, form all the intervals of viewing angles from the minimum and maximum of the chosen witnesses in that class at each step. The estimates below give separation across entire intervals. We can therefore use the ranks, directions and signs of Sections 3.1 and 4 before restricting to any proposed graph.

### 9.1. Centers close to the axis

Assume $`|w_X|\le c_0d_X`$. Split the marks according to whether every foot has norm at least $`\gamma d_X`$, for a small fixed $`\gamma>0`$. On the marks satisfying this condition use the ordered tree on dyadic $`d_X`$-bands. Section 3.1 applies in separated blocks. Send terminal arrivals to Section 7.

On the other marks there is one designated foot of norm at most $`\gamma d_X`$, taking $\gamma$ sufficiently small for Section 8. Use the ordered tree on dyadic $`z_X`$-bands, with Section 8 at the terminals. For any required fixed large $M$, by taking $\gamma$ small and $K$ large we have
```math
                    z_Y\ge K z_X\quad\Longrightarrow\quad d_Y>M d_X.   \tag{40}
```
Otherwise in (39) take $`|Q|\ge d_X/2,\ |S|\le\gamma d_Y`$. Then $`|V_X|+|V_Y|\le c_0(1+M/K)d_X/z_X`$, incompatible with the right side after division by $`|Q|+|S|`$, for $`\gamma M<1/100`$ and $K\ge100M$.

Take blocks separated by factors $K$ in height. Flag an occurrence in block $j\ge2$ by whether **both** tested feet have norm at least $`d_{j-1}^-/100`$. On any long list of steps with this flag, retain steps at least two apart. All foot norms progress as in Section 3.1 by (26), (40) and $`M>1000 C`$. Thus the number of flagged steps in a graph containing $`J_q`$ is bounded.

With sufficiently many steps we therefore have a long **consecutive** run of failures, common to all the edges since the flag was included in the code. For every chosen $Y$ on such a step, one tested foot $S$ is smaller than the threshold. Use any $X$ of the preceding block in (39) with $`|Q|\ge d_X/2`$, so $`|S|\le d_X/100`$. It follows that
```math
              \beta_Y\ge c a_X,\qquad \beta_X\le c_0 a_X                \tag{41}
```
for an absolute $`c>2c_0`$, by division by $`|Q|+|S|`$. Thus the intervals of $\beta$'s of consecutive failing steps increase by at least a factor two.

To check (9) for **both** endpoints use for $X$ the occurrence of this same edge on the preceding step. Both offsets are at most $`C d_X`$ and their vertical difference is at most $`C d_X^2/z_X`$. By equality of the two scores at $Y$, their squared stations differ by at most
```math
                    C(d_X |w_Y|+z_Y d_X^2/z_X+d_X^2).
```
One station has magnitude at most $`d_X/100`$. Since $`|w_Y|\ge c z_Y d_X/z_X`$, the two feet have norm $`O_C(K^{-1/2})|w_Y|`$. Increase $K$ for (9), and thin the run for as large a fixed ratio between its intervals as needed. Section 4 excludes $`J_q`$.

[Flags](Voronoi/Exponent/Flags.lean) checks the extraction of the run and its thinning. [NearOrder](Voronoi/Exponent/NearOrder.lean) applies the two orders to the actual marks, with the two terminal bands as inputs.

### 9.2. Centers away from the axis

Now
```math
                        c_0d_X\le |w_X|\le C d_X .                      \tag{42}
```
Use the $`d_X`$-order for all projections, sending terminal arrivals to Section 7. Only **two thresholds** are needed. Take $`0<\eta\le1/4`$ small enough that $`|q_i(X)|\le\eta d_X`$ implies the foot bound in (9), by (42). Choose $`0<\delta\le\eta`$ as small as needed for Section 10 given $`\eta,c_0,C,q`$. For each role record whether its foot has norm at most $`\eta d_X`$ and whether it has norm at most $`\delta d_X`$. These bits give a bounded partition. [Lean size split](Voronoi/Exponent/SizeTags.lean)

If both tested feet have norm at least $`\delta d_X`$, Section 3.1 applies immediately. If both have norm at most $`\eta d_X`$, use a flag as in Section 9.1, with threshold $`s d_{j-1}^-`$ for a sufficiently small fixed $`s>0`$. Again many flagged steps are excluded, using sufficiently large block separation. Take a long consecutive run of failures. In (39), at a failure $Y$ take the small tested foot $S$, and at any $X$ of the preceding block take the designated foot $Q$ of norm at least $`d_X/2`$.

Write $`T_X=w_X/|w_X|`$. Subdivide initially to keep all $`T_X`$ within a small mesh, and in a subclass require either $`T_X\cdot Q_h\le \kappa d_X`$ at all marks, or $`T_X\cdot Q_h>\kappa d_X`$ at all marks, with $\kappa$ sufficiently small given $C$. Choose $`s<\min(1/100,\kappa/10)`$. Put $`A=(|Q|^2-|S|^2)/2`$. By (39),
```math
 \beta_Y\left[T_Y\cdot(Q_h-S_h)-A/|w_Y|\right]\ \le\
 \beta_X\left[T_X\cdot(Q_h-S_h)-A/|w_X|\right].                        \tag{43}
```
Denote the brackets by $`B_Y,B_X`$. Their magnitudes are bounded by $`C' d_X`$, and $`B_Y-B_X\ge c'd_X>0`$, since $`A\ge d_X^2/10`$, $`|w_Y|`$ is arbitrarily large relative to $`d_X`$ by the separation, and the mesh error is arbitrarily small. For the first subclass $`B_X<0`$, by $`A/|w_X|\ge d_X/(10C)`$. Then (43) forces $`B_Y<0`$ and $`\beta_Y\ge(1+c'/C')\beta_X`$. For the second subclass $`B_Y>0`$, by the mesh, the bound on $S$ and the block separation. Thus $`B_X>0`$ and $`\beta_X\ge(1+c'/C')\beta_Y`$. The choice of direction is common on the run. The choice of $\eta$ gives (9). Thinning the run and using Section 4 proves the exclusion. [Lean viewing angles](Voronoi/Exponent/AwayPressure.lean)

In the remaining case one role is small, with norm at most $`\delta d_X`$, and the other large, with norm at least $`\eta d_X`$. [AwayOrder](Voronoi/Exponent/AwayOrder.lean) and [Orders](Voronoi/Exponent/Orders.lean) assemble the projections and both orders given the terminal bounds and the mixed test.

## 10. The mixed projection

**The remaining diameter test.** Under (42), one tested foot stays close to the origin while the other moves out on the scale of $`d_X`$. The lifted slice needs both feet to move, and the angular test needs both feet small. We will show that the difference of the two vertical offsets is comparable to $`d_X^2/z_X`$, and that these differences have a common scale over the graph. The witnesses then follow a short piece of one parabola closely enough for the separated case of Section 5.

### 10.1. A common vertical scale in the proposed graph

Write $I,J$ for the small and large sides of a proposed $`J_q`$. Put $`t=|w|,\ v=w/t,\ B_0=C/c_0,\ \theta=\eta/(4C)`$, and take $`\delta\le\theta c_0/4`$. Take a sufficiently small $`\xi>0`$, in particular $32\xi\le\theta^2$ and $`(1+B_0^2)\xi\le\theta/4`$. Restrict the site directions $`u_k`$ by role and the witness directions $v$ to boxes of diameter $\xi/2$. This uses the finite codes of Section 2 before testing the graph.

By (42) separation in $d$ gives any required separation in $t$. Reserve the first block. At every remaining witness, (26) at the earlier occurrences gives $`|p_k|\le\xi t/2`$ for **every** test label. Write $`s_k=u_k\cdot X`$. At an occurrence of edge $ij$, $i\in I,\ j\in J$, we have $`|s_i|\le\theta t/4`$ and $`3\theta t\le |s_j|\le B_0t`$, since $`|q_j|\ge4\theta t`$ and $`|q_j|\le |p_j|+|s_j|`$. For every label, the score in (2) differs from $`zp_{k,z}+s_k^2/2`$ by at most $\theta^2 t^2/16$. Hence for $`M_{ij}=p_{i,z}-p_{j,z}`$ the tie gives
```math
                   \theta^2 t^2\le z M_{ij}\le B_0^2t^2.                \tag{44}
```

Let $`H=\max M_{ij}`$ over the graph edges. Reserve the last block as well. If a label $k$ has its last witness at $t',z'$, then at every intermediate $t$,
```math
             t|u_{k,z}|\le t B_0 t'/z'\le \xi H .                      \tag{45}
```
Use (26), (44) on its own last edge and $`B_0 t\le \xi\theta^2 t'`$. Both (45) and the offset bound hold throughout the intermediate spans, which we can extend by a factor two at the upper end by increasing the gaps.

Take an intermediate witness of a maximizing edge $`i_*j_*`$ and put $`p^*=p_{i_*,z}`$. At this witness, $`zH\le B_0^2t^2`$. Thus **every** large label $j$ satisfies $`|s_j|\ge\theta t`$ here. Indeed the horizontal contribution differs from that of $`j_*`$ by at most $\xi t/2$ by the direction box, and each vertical contribution is at most $`\xi B_0^2t`$ by (45). Comparing with the small winner gives
```math
             z(p^*-p_{j,z})\ge\theta^2t^2/4,\qquad
             p^*-p_{j,z}\ge\theta^2 H/(4B_0^2).                        \tag{46}
```
Conversely, at an intermediate occurrence of any edge $ij$, drop the nonnegative station square of label $`i_*`$ in its comparison with $i$. By the same score error and the small station bound we get $`z(p^*-p_{i,z})\le\theta^2t^2`$. Consequently
```math
           p^*-p_{j,z}\le 2M_{ij},\qquad
           \theta^2 H/(8B_0^2)\le M_{ij}\le H.                         \tag{47}
```
In particular $`|p_{k,z}-p^*|\le 2H`$ on both sides. [Lean station bounds](Voronoi/Exponent/MixedPoint.lean) · [Common scale](Voronoi/Exponent/MixedPeak.lean)

### 10.2. A common parabola

Use $`t=|w|,\ v=w/t`$ and set
```math
            G=Hz/t^2,\qquad L_k=(p_{k,z}-p^*)/H .
```
At every intermediate witness, $G$ lies in a fixed compact subinterval of $(0,\infty)$ by (42), (44) and comparability. The $`L_k`$'s are bounded and $`L_i-L_j\ge c>0`$ on each edge. Moreover for all test labels
```math
                 |p_k|/t,\quad H/t,\quad t|u_{k,z}|/H\ \le\ \xi        \tag{48}
```
with $\xi$ as small as desired. These bounds hold throughout the span of the retained $t$'s. Use the first block for the offset bound. It also gives $`H\le 2\max_k |p_k|`$, which suffices for the second bound. For the third use the last block via (45). The separation is in $d$, hence also in $t$ by (42). Constant factors here and below can be absorbed by imposing finer tolerances.

Let $`v_0`$ be a horizontal unit vector in the chosen box of $v$. Use horizontal unit directions $`e_A,e_B`$ for the small and large roles respectively, with $`u_{k,h}=e_J+O(\xi)`$ for role $J$, using (48), the direction boxes and compatible signs. Put $`S_J=e_J\cdot v_0`$.

At parameter $t$ ask for a strict win of each edge on the test labels with $`|v-v_0|\le \xi`$ and $G$ in the fixed compact interval above. These are bounded-format tests and pass somewhere for each edge in each intermediate block. By Section 2 there is a whole interval $`[t_0,2t_0]`$ in the span of those blocks where every test passes. Indeed for each intermediate block with $t$-range $`[l,u]`$ use $`[l,2u]`$. These intervals are disjoint, so one avoids every cut. Take $`t_0=l`$ for that interval.

At any such win in this interval every label $k$ of role $J$ satisfies
```math
  \frac{u_k\cdot X}{t}=S_J+O(\xi),\qquad
  \frac{F_k(X)-z p^*}{t^2}=G L_k+\tfrac12 S_J^2+O(\xi).                \tag{49}
```
Indeed the vertical term in the first expression is $`G t u_{k,z}/H`$. The remaining errors follow directly from (2) and (48). At $`t=t_0`$, comparing two labels of a role at a win of each gives $`|L_k-L_{k'}|=O(\xi)`$, since $G$ is bounded below. Choose $`L_A,L_B`$ from one edge. Write $`\kappa=L_A-L_B\ge c`$ and
```math
                G_0=\frac{S_B^2-S_A^2}{2\kappa}.
```
Equality at every edge gives $`G=G_0+O(\xi)`$. In particular $`G_0`$ is bounded above and bounded away from zero, and so is $`S_B^2-S_A^2`$.

Apply (27) with $`B=t_0,\ A=t_0^2/H,\ z_*=p^*`$, using $\rho=z$. Thus $`D=H/t_0\le\xi`$. Take
```math
   Y_0=(v_0,G_0-p^*/A),\qquad U=(v_0,2G_0),\qquad W=(0,G_0).
```
For $`t=(1+h)t_0,\ 0\le h\le1`$, every edge has a strict witness at
```math
                        Y_0+hU+h^2W+O(\xi).                             \tag{50}
```
Indeed $`Y=((1+h)v,(1+h)^2G-p^*/A)`$. Thus we have the short arc of Section 5.3, with uniform errors.

### 10.3. The separated test at the base of the arc

For $J=A,B$ put
```math
          Q_J=(S_J e_J,L_J),\qquad B_J=(v_0-S_J e_J,G_0).
```
At $`Y_0`$ the $`v_k`$'s are bounded by (48), and each label of role $J$ satisfies
```math
                  Q_k(Y_0)=Q_J+O(\xi),\qquad
                  A_k(Y_0)=B_J+O(\xi).                                 \tag{51}
```
Indeed the original center is $`(t_0v_0,A G_0)`$, so its station divided by $`t_0`$ is $`S_J+O(\xi)`$ by the first calculation in (49). This gives both horizontal coordinates in (51). The vertical coordinate of $`Q_k`$ is $`L_k+(t_0u_{k,z}/H)(u_k\cdot X/t_0)`$. That of $`A_k`$ is $`G_0-p^*/A-D^2 Q_{k,z}`$. These give (51) since $`|p^*|/t_0\le\xi`$.

For $`M=Q_A-Q_B`$ and $`m=S_Ae_A-S_Be_B`$, the choice of $`G_0`$ gives the exact identities
```math
             M\cdot U=0,\qquad
             M\cdot B_A=-|m|^2/2,\qquad M\cdot B_B=|m|^2/2 .            \tag{52}
```
For example $`m\cdot v_0=S_A^2-S_B^2=-2\kappa G_0`$, which gives the first identity. In the other two subtract $`m\cdot S_J e_J`$ and add $`\kappa G_0`$. Since $`|m|\ge S_B^2-S_A^2`$, the margins are uniform. Each $`B_J`$ has length at least $`G_0`$. Taking the direction of $`B_J`$ as $`N_J`$, we have all the reference conditions of the separated test for the plane $M^\perp$ and $`T=U/|U|`$.

In particular the finite list of $h$'s in Section 5.3 depends only on the fixed margins. Take $\xi$ small enough in (48)–(51), then choose the meshes, block separations and number of blocks accordingly. This excludes $`J_q`$ by (50). No approximation of a difference between two almost coincident lines by the error in (49) is needed. The comparison for those lines uses the exact local polynomial in Section 5.2. [Lean normalization](Voronoi/Exponent/Parabola.lean) · [Uniform choice of errors](Voronoi/Exponent/ParabolicPrecision.lean) · [From the blocks to a leaf](Voronoi/Exponent/ParabolicBlocks.lean) · [Entire mixed test given the two cut bounds](Voronoi/Exponent/MixedTest.lean)

## 11. Conclusion and dependencies

The order by height in Section 9.1 uses Section 8 at its leaves. Both uses of the order by diameter in Section 9 use Section 7, which in turn ends with Section 5.4. No sum over all bands is taken. In Section 6.2 only fixed-ratio subdivisions and Section 5.4 are needed after the diameter order.

For clarity, first choose the size parameter $q$ in Section 2 and the tolerances of Section 4. These fix the grouping constant in (26). Choose the constants of Section 8 before $`c_0,\gamma`$ in Section 9.1. For (42) choose $\eta$ from the angular test, then $\delta$ from the mixed comparison with large endpoint at least $`\eta d_X`$. Take the cap on $`d_X/r_X`$ sufficiently small in terms of all these fixed choices, using Section 6.2 for the rest. In every tree the required number of steps and all evidence codes are independent of $n$. Parameters introduced on a proposed graph, such as $H$ in (45) or the regime transitions in (19), are used only to prove exclusion. Section 2 now proves (3), and Section 1 gives (1) in the generic case. [Lean reduction](Voronoi/Exponent/GeometricTests.lean) · [Lean proof of (3) with all five decomposition bounds](Voronoi/Exponent/ExactSets.lean)


## 12. Arbitrary lines and multiple ties

The issue with perturbation is that one multiple tie may account for many nearby components. Instead of assuming that all these components survive a perturbation, we first pay for certain points by sampling. We then bound the number of components meeting each of them by studying one small sphere. A second sample counts components that never need to be charged to a point. [Lean classification](Voronoi/Arbitrary/Charges.lean) · [Count](Voronoi/Arbitrary/Reduction.lean)

Use $N\ge1$ distinct unoriented lines. Duplicates always win together, so merging them preserves the partition into components. Write $T(x)$ for the winning set at $x$, $`R_S`$ for the exact winning locus of $S$, and $`E_S`$ for its unrestricted equality locus. Each locus given by polynomial sign conditions has finitely many connected components by Appendix B, even for format depending on $N$. Thus each component is relatively open as well as relatively closed. We need uniform constants only in bounded format. [Lean finiteness](Voronoi/Arbitrary/Finiteness.lean) · [Duplicates](Voronoi/Arbitrary/Collapse.lean)

**Transfer lemma.** Suppose every generic input of $r$ lines, for $1\le r\le N$, has at most $D r^2$ features, with $D\ge1$. Then every input of $N$ lines has
```math
                        O\big(D N^2(1+\log N)\big)
```
features. Appendix D gives the same estimate for memberships and incidences. In particular we may take $`D=O_\epsilon(N^{\epsilon/2})`$ by Section 11. All implied constants in the transfer itself are absolute.

We will use two facts. First, the total number of labels at certain exceptional points is within this budget (Section 12.2). Second, only $O(m)$ components can approach a point with $m$ winners. To prove the second fact, put a small sphere around the point and join each tie on the sphere to the labels that win there. We obtain a planar graph (Sections 12.3–12.4). The remaining components can be counted along curves by a variant of the generic argument (Section 12.5).

### 12.1. Sampling

We sample from $h$ labels where $h\le N$. For a bin $`b\le m<2b`$, $1\le b\le h$, assign each label independently a uniform color in a set of $32b+7$ colors. Retain the seven colors numbered zero through six. If $r$ survive, then
```math
             \mathbb E r=O(h/b),\qquad \mathbb E r^2=O((h/b)^2).
```
The second statement follows by counting equal and distinct ordered pairs separately. Within a specified set of $m$ labels require exactly $k$ specified survivors and prescribe the color of each. For $k=3,4$ this has probability at least $`\tfrac12(32b+7)^{-k}`$, by the union bound on the other labels.

Suppose at least $\max(3,m/2)$ of the $m$ labels are available for choosing a triple. There are $\Omega(b^3)$ choices. In the **three-label test** require exactly one of these triples, all color zero, to survive among the $m$. In the **four-label test** prescribe in advance for each triple an additional label among the $m$, with one specified nonzero retained color. Require exactly these four to survive among the $m$, the triple again with color zero. For each test, successes from different triples are disjoint, since the color-zero survivors identify the triple. The probabilities of success are therefore $\Omega(1)$ and $\Omega(1/b)$, respectively. We use dyadic bins. [Lean sampling](Voronoi/Arbitrary/Sampling.lean)

### 12.2. Exceptional points

At $x$ let $T=T(x)$, $`m=|T|`$. Group the winners by foot. Write $M=M(x)$ for the number of labels in groups of size at least two. Call these labels repeated and the others singletons. A mixed point has $`M>0`$ and at least two different feet. We first have
```math
 \sum_{\text{zero-radius ties}}m\le 2\binom N2,\qquad
 \sum_{\text{mixed points}} M\le 4\binom N2.                            \tag{53}
```
Indeed a repeated pair determines its intersection $p$ and a common normal $p+tv$, with $`|v|=1`$. On this normal each competitor's squared distance minus $t^2$ is concave, with quadratic coefficient $-(u\cdot v)^2$. The feasible set is an interval containing zero. At an interior equality the difference must vanish identically, by nonnegativity on the interval, concavity and polynomiality. Its line then passes through $p$ perpendicular to $v$, by the constant and quadratic terms. Thus a repeated pair accounts for at most two mixed points and one zero-radius tie. A repeated group of size $j$ uses $\binom j2\ge j/2$ pairs. [Lean mixed points](Voronoi/Arbitrary/Mixed.lean) · [Weights](Voronoi/Arbitrary/Marks.lean)

At a tie of three different feet the two score differences have independent gradients as in Section 1. Its equality curve has an interval coordinate by the inverse function theorem. Call a tie **continuing** if there are at least three foot groups and near the point all its winners agree on one such triple's entire equality curve. This then holds on every such triple. Indeed the first open arc lies in the second curve, and an injective continuous map of a real interval to the real line takes an interior point to an interior point of its image. All outsiders lose nearby.

Call the following points exceptional.

* All multiple ties at zero radius.
* Positive ties with $m\ge3$, at least two different feet, and fewer than $\max(3,m/2)$ singletons. In these cases $m\le3M$.
* Positive ties with at least $\max(3,m/2)$ singletons which are not continuing.

**The sum of $m$ over exceptional points is $O(D N^2(1+\log N))$.** By (53) only the last class needs proof. Take any finite subset in the bin $`b\le m<2b`$ and disjoint open balls about its points. At each point and for each triple of singleton labels, some fourth winner fails to agree on the entire local triple curve, however closely we restrict it. Otherwise there would be a common neighborhood of agreement by finiteness. Complete the two independent differences of the triple by a linear coordinate. The inverse function theorem with the line data as parameters gives a parameterization of the triple curve continuous also in these data. Take a short closed parameter interval starting at the center whose other endpoint has a strict sign for the fourth difference. Keep the curve inside the ball with strict gaps to nonsupporters of the original center. These last requirements persist under small perturbations by compactness.

Translate the fourth line by a small positive amount along one of six signed coordinate directions so that at the center its difference takes the opposite sign. This is possible since the first variation of its score is the dot product of its nonzero residual with the displacement. Prescribe this direction by the additional color in the four-label test. After sampling from the $N$ labels, perform the indicated translations of all nonzero retained colors simultaneously, leaving color zero unmoved. At every success the three defining lines are unchanged. Strict gaps and the two strict endpoint signs hold for a sufficiently small common translation size. They persist under a further sufficiently small generic perturbation by continuity of the triple parameterization, using Appendix C. [Lean sign change](Voronoi/Arbitrary/Crossing.lean) · [Simultaneous perturbation](Voronoi/Arbitrary/Quartets.lean)

The intermediate value theorem gives a winning quartet inside each successful ball. The resulting points are distinct zero-dimensional features by full rank. Thus at most $D r^2$ successes are possible. Taking expectations gives $O(D N^2/b)$ points in the bin by Section 12.1. Weighting by $2b$ and adding bins proves the claim, first for arbitrary finite subsets and hence for the full list. [Lean sum](Voronoi/Arbitrary/Noncontinuing.lean)

### 12.3. Paths on a small sphere

Fix any multiple tie $x$ and a sufficiently small sphere centered there. Outsiders lose throughout. Write $t$ for the sphere radius, $w$ for a unit direction, $`b_i=q_i(x)`$ and $`a_i=b_i-x`$. By (2), the comparison of $i,j\in T$ at $x+tw$ is exactly
```math
   G_{ij}(w)=(b_i-b_j)\cdot w+
      \tfrac t2\big((u_i\cdot w)^2-(u_j\cdot w)^2\big)\ge0 .
```
For each repeated label take two representatives given by normalizing $`a_i\pm\lambda u_i`$ for a sufficiently small fixed $`\lambda>0`$. At zero radius of the original tie this gives $`\pm u_i`$. For a singleton keep just the plus representative. For any different foot, $`(b_i-b_j)\cdot a_i=|b_i-b_j|^2/2>0`$. Thus at the chosen representatives $z$ of $i$ all these dot products $`(b_i-b_j)\cdot z`$ have a common positive lower bound $\beta$. If none occur take any $`\beta>0`$.

From any direction $w$ at which $i$ wins weakly, go toward its representative $z$. For a repeated label choose the sign according to $`u_i\cdot w`$, using a fixed choice at zero. Put $v=(1-s)w+sz$, $0\le s\le1$, and normalize $v$ to $w'$, using $w'=0$ provisionally at zero. We claim $v\ne0$ and that $i$ wins strictly at $w'$ for every $`s>0`$.

For common feet this follows by linear comparisons. At $w$ the chosen signed projection of $i$ dominates both signed projections of $j$. At $z$ the domination is strict since distinct lines through a point are nonparallel and $`a_i=a_j`$ is orthogonal to both directions. Thus the same strict comparisons hold at $v$ for $`s>0`$, precluding $v=0$. For different feet put $`c=|v|`$. For any unit $u$ write $A=u\cdot w'$, $B=u\cdot w$. Then $`|c-(1-s)|\le s`$ and $`|cA-(1-s)B|\le s`$, so
```math
  \big|cA^2-(1-s)B^2\big|
   =\big|(cA-(1-s)B)(A+B)+(1-s-c)AB\big|\le3s .
```
Consequently $`cG_{ij}(w')\ge(1-s)G_{ij}(w)+s(\beta-3t)>0`$ for $`s>0`$ and $`t<\beta/3`$, again precluding zero. These paths are arcs of great circles or constant. [Lean chord estimate](Voronoi/Arbitrary/Chord.lean) · [Paths](Voronoi/Arbitrary/Arcs.lean)

**Planar incidence lemma.** Draw a bipartite graph on any finite set of tie points on the sphere and the representatives of any set $K\subseteq T$. For each chosen point $y$ join it by the above arc to the chosen representative of every winning label in $K$. The choice of sign at zero is fixed once for each incidence.

This is a plane drawing on the sphere. The vertices at the representatives are strict wins, distinct for different labels, with opposite strict signs for the two representatives of the same label. The interiors of arcs going to different representatives are disjoint by the very same strict inequalities. An interior cannot meet a tie point. Finally, two arcs to the **same** representative cannot overlap except there. Both are shorter than a semicircle, since the normalized segment never goes through zero. Any further intersection would put them on the same great circle, leaving them in the same direction from the representative. The nearer tie point would then be in the interior of the longer arc. [Lean projection and drawing](Voronoi/Arbitrary/Drawing.lean)

Two consequences of Euler's formula will do all the counting.

* If $`l(y)=|K\cap T(y)|\ge3`$ at each of $s$ selected points, the number of edges is at least $3s$ and at most $`2(s+2|K|)`$, since the graph is simple, bipartite and planar. Thus $`s\le4|K|`$ and the edge count is at most $`12|K|`$. As this holds on every finite selection, we have
```math
                        \sum_{y:\ l(y)\ge3}l(y)\le12|K| .
```
* The graph on $K$ of label pairs occurring as exact winning sets somewhere on the sphere has at most $`6|K|`$ edges. Select one point per such pair, incident with just two representatives, then suppress each selected point of degree two. The resulting planar graph on at most $`2|K|`$ representatives is simple because each label pair was used only once. The estimate applies to every restriction to a subset of $K$.

**Formal version.** Lean uses only disjointness of independent edges. Stereographic projection from a point outside the finitely many great circles gives a plane drawing with this property. The graph lemma of Section 2.1 gives constant outdegree by taking $X=2$ and $q$ large enough for the entire graph, since no forbidden plane network of any size can occur. To first bound $s$, choose three labels per point and draw the corresponding triangle on the representatives via that point. Any two edges through it share an endpoint. There are $`O(|K|)`$ possible triangles in this graph, since each contains a directed path of length two. Three different points using the same three representatives would draw $`K_{3,3}`$, so even for fixed labels with either sign there are at most $2\cdot2^3$ points. Apply the graph lemma once more to all point-representative incidences to bound their sum. [Lean plane obstruction](Voronoi/Arbitrary/Network.lean) · [Triangle count](Voronoi/Arbitrary/Tallies.lean) · [Bipartite graph](Voronoi/Arbitrary/Hubs.lean) · [Total](Voronoi/Arbitrary/LinkMass.lean)

### 12.4. Components incident at a point

We say a component is incident at $x$ if its closure contains $x$. All but at most one incident component meet every sufficiently small sphere about $x$. Indeed one component contains $x$, and for any other the distances from $x$ form a positive interval with infimum zero. We can take one common radius by finiteness. Avoid all exceptional and mixed points on the sphere, using (53) and Section 12.2. [Lean choice of sphere](Voronoi/Arbitrary/Sphere.lean)

**Pairs at a larger tie.** Fix a sphere point $y$ with winners $U$, $`|U|\ge3`$, and a pair $S\subset U$. At most four components of $`R_S`$ are incident at $y$. There are two cases.

* If the feet are distinct the tie is continuing by our choice of radius. Use two score differences for the pair and one third label together with a third coordinate. On the smooth bisector the triple curve cuts this coordinate disk into two sides. All other tied differences on that disk vanish precisely on the same axis locally, by continuation for each triple with the pair and regularity. Thus each side has constant strict comparisons and at most one side can win, proving uniqueness. Moreover the winning side, if present, reaches the entire local equality curve in its closure. This proof works also if just the two pair labels are singletons and the tie is continuing, since each third foot is distinct from theirs.
* If the feet all coincide, the comparison among $U$ in a ball is exactly by absolute linear projections from $y$. Separate the signs for the two members of $S$. In each of the four cases the strict pair set in that ball is convex by the linear comparisons and strict gaps to outsiders. Neither projection can vanish when beating a third member strictly.

There is no other case because the sphere avoids mixed points. [Lean continuing pairs](Voronoi/Arbitrary/Pair.lean) · [Shared feet](Voronoi/Arbitrary/Pure.lean)

**First take $K=T$.** Count incident components $C$ with exact set $S$, $`|S|\ge2`$, excluding the one containing $x$. If $`|S|\ge3`$, each uses a different point counted in the sum above. For $`|S|=2`$, draw one edge for each such pair occurring on the sphere, choosing one exact pair point per edge. There are $O(h)$ pairs by the planar incidence lemma. If $\overline C$ reaches no larger tie on the sphere, $C$ meets the pair bisector section in a relatively open and closed subset. Indeed every limit on that section then has exact winners $S$, and $C$ is relatively open and closed in $`R_S`$. At every exact point the other labels have strict gaps. Appendix B now gives $O(1)$ such components per pair.

At a larger tie $y$ on the sphere, at most $6l(y)$ of the drawn pairs occur among its $l(y)$ labels, by the second consequence of that lemma. With at most four incident components per pair and the sum in the first consequence, this gives $O(h)$ components in all. This bound with $h=m$ suffices for every exceptional point.

**A smaller $K$ for mixed continuing centers.** Suppose $x$ is mixed and continuing with at least $\max(3,m/2)$ singletons. Here we pay only for incident components with $S\ne T$ containing at least one repeated label at $x$, still with $`|S|\ge 2`$. The common curve supplies two different points on the small sphere at which every label of $T$ wins, one on each side of $x$. For each representative of a repeated label collect all singleton labels sharing a tie with it, using that representative, at sphere points with winning set different from $T$.

There are at most two such singleton labels per representative. Otherwise use the two common points and that representative as one side of a $`K_{3,3}`$, with three distinct singleton representatives on the other side. For the first two rows use the singleton paths directly from the common points. For the third row use the repeated-label path to the sharing point followed by the singleton path. The interior strict comparisons and the exclusion of the common points as sharing points make independent edges disjoint. This contradicts Appendix A. [Lean network](Voronoi/Arbitrary/Network.lean) · [Restricted labels](Voronoi/Arbitrary/Neighbors.lean)

Take $K$ to consist of all repeated labels and the collected singleton labels. Then $h\le5M$. Every proper winning set on the sphere containing a repeated label lies wholly in $K$. Thus every component under consideration has $S\subseteq K$, since it meets the sphere. At a larger tie $y$ on the sphere in its closure, either all winners belong to $K$ or all of $T$ win. In the latter case there are at most two such points, since three would give a $`K_{3,3}`$ using any three singleton representatives. Even $O(h)$ per such point is affordable, including when $h=2$. All previous counts therefore apply, giving $O(M)$ components in this case, summable by (53). [Lean restriction](Voronoi/Arbitrary/Scope.lean) · [Incidences](Voronoi/Arbitrary/IncidentCount.lean) · [Local bound](Voronoi/Arbitrary/Local.lean)

### 12.5. Maximal ties for the remaining components

Strict single-site components number at most $N^2$. Indeed if $i$ wins strictly at a point then its foot lies on no other line, since that line would be at least as close. Strict victory persists along the segment to the foot, by the triangle inequality. Each line minus its intersections has at most $N$ intervals. [Lean singletons](Voronoi/Arbitrary/Singleton.lean)

Let $C$ be a component of $`R_S`$, $`|S|\ge2`$. Discard all components paid for at exceptional or mixed continuing points above. No point of $\overline C$ can now have all its winners sharing a foot. Indeed any such point at zero radius is exceptional. At a positive-radius point move toward the common foot. The winners stay tied and all others lose strictly apart from possibly at the foot, by concavity as in Section 12.2. Comparisons among the winners are invariant under translation along the segment, since the displacement is orthogonal to all their lines and their feet coincide at the starting point. On each closed subsegment stopping short of the foot there is a uniform strict gap to outsiders. Thus points of $C$ sufficiently close to the start can be translated along the subsegment while staying in $C$. Passing to limits puts the common foot in $\overline C$, a contradiction. [Lean translation](Voronoi/Arbitrary/Normal.lean)

Choose $x\in\overline C$ maximizing $`m=|T(x)|`$. Write $T=T(x)$. As in Section 1 we have $S\subseteq T$, and $`\overline C\cap E_T`$ consists entirely of exact $T$ points. If $S=T$, this intersection equals $C$ and is relatively open and closed in $`E_T`$, by the strict outside gaps and relative openness and closedness in $`R_T`$. For $m=2$ this gives $O(N^2)$ components in total by Appendix B. [Lean pairs](Voronoi/Arbitrary/Unrestricted.lean)

For $m\ge3$, every maximal point for a remaining component is continuing with at least $\max(3,m/2)$ singletons. If $S\ne T$, all members of $S$ are singletons there, by the mixed-center count. There cannot be three such members in $S$, since their local equality curve would force all of $T$ to tie, contradicting the presence of exact $S$ points arbitrarily close. Thus $S$ is a pair. The continuing case of Section 12.4 applies, since each other member of $T$ has a foot distinct from both pair feet. It follows that $`\overline C\cap E_T`$ contains the entire nearby common curve, with at most one incident component per such pair.

Choose any triple $U$ of singletons at $x$. The component through $x$ of the unrestricted triple equality locus **with distinct feet** lies entirely in $`\overline C\cap E_T`$. Indeed the intersection with this locus is relatively closed. At every point of intersection the winners are exactly $T$, so the point is again maximal. The previous arguments for $S=T$ and $S\ne T$ give relative openness by continuation of this triple. The triple need only have distinct feet throughout this component. Its labels need not stay singleton. [Lean propagation](Voronoi/Arbitrary/Maximal.lean)

Apply the three-label test to the chosen maximal points with $`b\le m<2b`$, using all singleton labels there as available choices and sampling from the $N$ lines. On success, the surviving triple wins strictly over all other retained labels at the chosen point. All such triples persist in one simultaneous generic perturbation of the sample by independent gradients, strict gaps and Appendix C. Thus there are at most $D r^2$ distinct successful triples.

For each such triple, its original distinct-foot equality locus has boundedly many components by Appendix B. For each of these components all charges use the same $T$ by propagation, since the entire component belongs to $`R_T`$. Every component making this charge approaches a single common point on that curve. By Section 12.4 with $K=T$ there are $O(m)=O(b)$ such components. Thus the expected number of successful original components in the bin is $O(D b(N/b)^2)$. Each original component succeeds with probability bounded below by an absolute positive constant. The sum of $1/b$ over dyadic bins is bounded, so this part costs $O(DN^2)$. [Lean perturbation](Voronoi/Arbitrary/Subfamily.lean) · [Multiplicity](Voronoi/Arbitrary/Prices.lean) · [Sample count](Voronoi/Arbitrary/ContinuingCount.lean)

**Conclusion.** The exceptional points cost $O(DN^2(1+\log N))$. The repeated labels at mixed continuing points cost $O(N^2)$ by (53). All other components together cost $O(DN^2)$. This proves the transfer lemma, hence (1) without any general-position assumption.

Apply the generic result with exponent $2+\epsilon/2$, so $`D=O_\epsilon(N^{\epsilon/2})`$. The extra logarithm costs at most another $`O_\epsilon(N^{\epsilon/2})`$. The proof in Lean uses exactly this split. It also permits repeated lines in a labeled input by merging equal distance functions. [Lean transfer](Voronoi/Arbitrary/Transfer.lean) · [Growth](Voronoi/Arbitrary/Losses.lean) · [Labeled families](Voronoi/Arbitrary/Upper.lean) · [Affine lines with metric distance](Voronoi/Lines.lean)

The logarithm in this last step can be removed for features alone. A [separate proof](FEATURES.pdf) counts a feature only at a minimum in its closure and cuts a small section just above that minimum. This gives $O(DN^2)$ without affecting the argument for (1). [Lean statement](Voronoi/Levels.lean)

## Appendix A. Graphs and drawings

### A.1. Proof of the graph lemma of Section 2.1

Let $X,q\ge 1$ be integers with $X^q\ge n$. We show that minimum degree greater than $4(8X)^3$ in a nonempty graph on at most $n$ vertices forces a $`J_q`$. The three searches will give the three vertices on one side of the subdivision.

We first prove a reduction. In a nonempty graph of minimum degree greater than $8XD$, for an integer $D\ge1$, we can find a nonempty subgraph of minimum degree greater than $D$, and a root outside the subgraph from which **each subgraph edge** can be reached as follows. There is a path of length at most $q$ to one endpoint, meeting the subgraph only at that endpoint.

Use breadth-first layers from any root. At layer $A$ of index $i$, $1\le i\le q$, let $B$ be the next layer and $W$ all earlier layers. Maintain the bound of $`4D|A|`$ on edges from $A$ to $W$, true at $i=1$. Take the graph on $A\cup B$ of edges incident with $A$. If its degree sum is greater than $`2D(|A|+|B|)`$, delete vertices of current degree at most $D$ until none remain. At least one edge remains by the strict inequality. Every surviving edge has an endpoint in $A$, reached through $W$ as required. Otherwise,
```math
                 8XD|A| < 4D|A| + 2D(|A|+|B|),
```
so $`|B|> X|A|`$. The edges from $B$ to earlier layers all go to $A$, and their count is at most $`2D(|A|+|B|)\le4D|B|`$, propagating the bound. Growth for $q$ steps would give more than $X^q$ vertices. This proves the reduction.

Starting from minimum degree greater than $4(8X)^3$, apply the reduction three times to nested subgraphs. In the last graph choose three disjoint edges, possible since a maximal matching of size at most two would cover every edge by at most four vertices. For each of the three roots, take the three paths to these edges, omitting their final endpoints. Their union is connected, has at most $3q$ vertices and is disjoint from the entire next subgraph. We have three disjoint connected sets, disjoint also from the three edges, each adjacent to all three edges. Choose one joining edge for each of the nine adjacencies. Within each of the six connected sets (counting each matching edge as a set), take a tree connecting its three attachment vertices. Their median in this tree has paths to the three vertices disjoint except at the median. If two attachment vertices agree take that vertex as median, allowing paths of length zero. Together these paths and the nine joining edges give a $`J_q`$ on at most $9q+6$ vertices.

Thus in every nonempty subgraph some vertex has degree at most $4(8X)^3$. Repeatedly remove such a vertex and orient its remaining edges outward. With $`X=\lceil n^{1/q}\rceil`$ this gives outdegree $`O(n^{3/q})`$. [Lean layer reduction](Voronoi/Exponent/Layers.lean) · [Lean obstruction and orientation](Voronoi/Exponent/Obstruction.lean)

### A.2. A direct check of the two drawing arguments

We prove the obstruction used in Sections 2, 3, 4 and 12 with arbitrary continuous paths. It also allows the stars in Section 4.5 to be drawn on the entire model before discarding unused vertices. For a star with a single neighbor $a$, take $`l_b=a`$ and choose $`r_b>a`$ so close that no base vertex lies strictly between them. The same separation proof works.

In the lifted test we first want a point of the projection sphere missing from the drawing. On any active line take $P$ of norm $R$ on the half-line **opposite** the prescribed station sign. Such a point exists since the offset has norm less than $R$. Every projected path misses the direction from $O$ to $P$. Indeed, at a slice point $Q$ on this ray, the lower support belonging to its chord has value $R^2$ at $Q$, strictly less at $O$ and at most $R^2$ at $P$, so $`|Q-O|\ge|P-O|`$. The tangent $`Z\mapsto 2P\cdot Z-|P|^2`$ to squared norm has value $R^2$ at $P$, strictly less at $O$, and at most $R^2$ at $Q$ by interpolation. This gives the reverse inequality. Hence $Q=P$, forcing equality at $P$ in the chord support, impossible by the signs and disjointness of the lines. Stereographic projection from the omitted point gives plane paths. [Lean omitted point](Voronoi/Exponent/SlicePole.lean) · [Stereographic projection](Voronoi/Exponent/Stereo.lean) · [Graph of projected paths](Voronoi/Exponent/SliceGraph.lean)

Suppose now that a $`J_q`$ has plane paths separating independent edges. Concatenation gives the same property for the nine paths of $`K_{3,3}`$. This also works directly for the six disjoint connected sets in Appendix A.1. Choose one vertex in each set and join vertices on opposite sides using only their two sets and one edge between them. [Lean passage to nine paths](Voronoi/Exponent/PlaneModel.lean)

Identify the plane with $\mathbb C$. For any continuous path $f$ avoiding $z$, let $T(f,z)$ be the value at $1$ of the continuous square root of
```math
                            \frac{f(t)-z}{f(0)-z}
```
starting at $1$. This exists uniquely by path lifting for the square map on the punctured plane. If $f,g$ have disjoint images, continue the square root of $(f(s)-g(t))/(f(0)-g(0))$ over the unit square starting at $1$. Comparing the two ways around its boundary gives
```math
              T(f,g(0))T(g,f(1))=T(g,f(0))T(f,g(1)).
```
Indeed on any side, division by the initial root gives exactly the normalized square root for that side. [Lean proof with covering maps](Voronoi/Exponent/PlaneRoots.lean)

Write $`f_{ij}`$ for the path from $`a_i`$ to $`b_j`$, $1\le i,j\le3$. All endpoints that we compare below are distinct since each comparison uses independent edges. Write
```math
 U_{ij,k}=T(f_{ij},a_k),\qquad V_{ij,l}=T(f_{ij},b_l),
 \qquad D_i=\prod_{j\ne l} V_{ij,l},\qquad P_i=\prod_j(b_j-a_i).
```
For $i\ne k$, multiply the identities $`U_{ij,k}V_{kl,j}=U_{kl,i}V_{ij,l}`$ over the six ordered pairs $j\ne l$. Every $U$ appears twice on its side, and $`U_{ij,k}^2=(b_j-a_k)/(a_i-a_k)`$. Thus
```math
              \frac{P_k D_k}{(a_i-a_k)^3}
                    =\frac{P_i D_i}{(a_k-a_i)^3}.
```
The three nonzero numbers $`P_i D_i`$ would be pairwise negatives of one another, a contradiction. [Lean obstruction](Voronoi/Exponent/PlaneObstruction.lean)


## Appendix B. Uniform real-algebraic tests

Here is a direct proof of the real-algebraic facts needed for (3). The proof works with arbitrary functions of the input parameters as coefficients. For instance, a set of at most $k$ sites can be given $k$ slots, with flags to exclude unused slots. All finiteness bounds below depend only on the format. In the formal argument a single polynomial over the ring of coefficient functions simultaneously describes all parameter choices. [Lean formulas](Voronoi/RealAlgebra/Formulas.lean)

**Eliminating one coordinate.** For a finite list of polynomials in a variable $y$ we claim there is a finite list of tests on the coefficients, each a polynomial sign, determining which simultaneous sign vectors are realized as $y$ ranges over the real line. We can retain the signs of all coefficients, so degree drops and identically zero specializations are detected. In particular signs at both infinities are fixed.

If a list is closed under differentiation, the set realizing any one sign vector is an interval, possibly a point or empty. More precisely, start at a point with the indicated signs and take a second point where each nonzero sign is allowed to weaken to zero, with prescribed zeros unchanged. All intermediate points have the original signs. Induct on degree. The derivative signs make each polynomial monotone on the intervening interval, and a nonzero polynomial cannot be constant zero on an open subinterval. [Lean proof](Voronoi/RealAlgebra/Thom.lean)

Prove the claim by induction on the maximum formal degree and then the number of polynomials of that degree. The constant case is immediate. Remove one polynomial $p$ of highest degree and close the remaining list, with $p'$ adjoined, under differentiation. Call it $S$. For each $q\in S$ add the pseudo-remainders of $p$ by each positive-degree truncation of $q$ that has a nonzero formal leading coefficient, including $q$ itself if nonconstant. Each has degree strictly below the maximum. These are obtained by multiplying by the leading coefficient and subtracting a multiple of the divisor at each step of division. Thus at a root of a nonzero specialization of $q$, the sign of $p$ is recoverable from the appropriate remainder sign and the leading coefficient sign, using the actual degree. Apply the induction hypothesis to the enlarged list without $p$. [Lean remainders](Voronoi/RealAlgebra/Remainders.lean)

Consider two specializations matching the tests. At each root of a nonzero member of $S$ in the first, the induction hypothesis now supplies a point with all the same signs including that of $p$ in the second. At an interior point between consecutive roots, use the signs of $S$ to obtain an interior representative in the second. For an exterior end use a sufficiently remote point with the fixed signs at infinity. If $p$ specializes to a constant its sign is known. Otherwise $p'$ is nonzero throughout this open interval, so $p$ there is strictly between its endpoint values. Any strict sign needed at an endpoint is transferable into the second interior sign set. Indeed the matching endpoint signs of $S$ are weak versions of the interior signs, so approach the matching endpoint along the segment from the representative. If the required sign of $p$ is zero, both strict signs are available and the intermediate value theorem applies inside that sign set. Interchanging the specializations proves the claim. Iterating eliminates quantified variables. On a single remaining axis, cut at the roots of the nonzero specialized polynomials. [Lean interpolation](Voronoi/RealAlgebra/Strip.lean) · [Projection](Voronoi/RealAlgebra/Projection.lean) · [Line cuts](Voronoi/RealAlgebra/Line.lean)

**Choosing a witness.** Every realized sign vector has a sample at a root of a nonzero polynomial from a uniformly finite auxiliary list. Include the given polynomials, $y$, the translates by $1$ and $-1$, and derivatives of products of two given polynomials, permitting repeats. In a bounded open gap between roots take a derivative root by Rolle's theorem on the product of the two endpoint polynomials. On an outer interval go one unit past its endpoint. If there are no roots take zero. [Lean samples](Voronoi/RealAlgebra/Samples.lean)

Close the enlarged list, including any extra tests wanted **at the sample**, under differentiation. Keep its projection tests and coefficient signs fixed. The same enlarged sign vector is realized throughout the parameter set and singles out one root, since its realization is an interval contained in a finite zero set. The root depends continuously on parameters wherever coefficients are continuous there. At a given root take a nonzero vanishing polynomial of smallest specialized degree among this list. Its derivative is nonzero at the root. All derivatives of positive order have constant signs in a neighborhood of the root, including the ones identically zero. Take fixed points just to the left and right in this neighborhood. Their derivative signs persist at nearby parameters, and agree with those at the matching root. By interval convexity they hold up to that root from each test point. The polynomial has opposite strict signs at the test points, which also persist. Strict monotonicity therefore traps the matching root between them. This proves continuity. Choose successive coordinates by applying this argument first to the projection tests for the later coordinates. [Lean continuity](Voronoi/RealAlgebra/RootContinuity.lean) · [Selection](Voronoi/RealAlgebra/Selection.lean)

For Section 4.2 choose the positive height first, after projecting the other output coordinate. In the auxiliary sample polynomials in $t,\rho$, collect powers and take the absolute values of the coefficients, allowed as parameter functions. Use as extra tests all the pairwise monomial comparisons of Section 4.2 for each polynomial. A sample is a root of a polynomial nonzero even after fixing the starting $t$, hence of a nonzero bivariate polynomial. At that positive sample two distinct terms are comparable by the finite sum estimate. Their comparison persists throughout the interval, exactly as required in (14). [Lean collection](Voronoi/Exponent/Bivariate.lean) · [Balance](Voronoi/Exponent/BalanceSigns.lean) · [Joint choice](Voronoi/Exponent/BalancedChoice.lean) · [Application](Voronoi/Exponent/AngularDecomposition.lean)

**Path components.** For polynomials on a line, equal signs of the derivative closure ensure connection by a segment preserving the prescribed signs. Inductively assign points a finite code consisting of these signs in the final variable together with the code on the base for the projection tests needed for continuous choice of those signs. For equal codes, join the base points by induction and lift the path by continuous choice. At either end join vertically by the interval property. Hence each nonempty code lies in a single path component of the original sign condition. The number of codes is uniformly bounded. [Lean paths](Voronoi/RealAlgebra/Paths.lean) · [Three-dimensional tests](Voronoi/Exponent/SingleTests.lean) · [Height and short arcs](Voronoi/Exponent/TallDecomposition.lean) · [Mixed cuts](Voronoi/Exponent/MixedDecomposition.lean)

## Appendix C. Generic perturbations

We record an elementary justification of the density used in Section 12. Use the usual topology on the unit directions and closest points to the origin. We can make all directions nonparallel by arbitrarily small perturbations. For any one pair this condition is open and dense, since a tilt of one direction toward a common normal suffices. Now translate the lines individually, keeping these directions.

Fix a subset $T$ of labels and prescribed velocities $`v_i`$ for the lines. At a tie $X$ for $T$, consider the condition
```math
  \exists\, d\in\mathbb R^3\qquad R_i(X)\cdot(d-v_i)
                        \text{ is constant over } i\in T.
```
Along translations by $`t v_i`$, the set of parameters $t$ admitting a tie violating this condition is finite, with size bounded for a fixed number of labels. Indeed the condition, its negation and existence of a violating tie are all real polynomial sign formulas with quantifiers. Outside uniformly many cuts, if there is a violating tie, there is a differentiable choice of such a tie locally in $t$. This need only select *some* violating point. For differentiability, apply Appendix B to the three coordinates successively. At the parameter in question the selected root satisfies a polynomial with nonzero derivative from the enlarged list. That equation continues to hold, so the implicit function theorem and continuity give differentiability, starting from polynomial coefficients and continuing with differentiable coefficients. But differentiating the squared-distance equalities gives exactly the displayed condition with $d=X'(t)$, a contradiction. [Lean smooth selection](Voronoi/RealAlgebra/SmoothLine.lean) · [Velocity cuts](Voronoi/Perturb/VelocityCuts.lean)

Use one test for every choice of $T$, a label $i$ and a coordinate axis. Its motion translates just line $i$ along that axis. Let $h$ be the number of tests and $B$ a common bound for the exceptional counts. Use a separate parameter for each test, adding all translations. Choose $`m>hB`$ distinct sufficiently small possible values for every parameter. With all others fixed, at most $B$ of the $m$ choices fail the corresponding test, so fewer than all $m^h$ choices fail at least one test. This reasoning allows coincident directions among the tests. [Lean simultaneous choice](Voronoi/Perturb/GridMoves.lean)

At every positive-radius tie of the resulting configuration, for each tied line choose an axis having nonzero dot product with its residual. The conditions for these motions show by linear combination that every prescribed vector of first-order changes of the scores on $T$, modulo adding a constant, can be obtained by moving the center. This gives full rank, hence $`|T|\le4`$. Two intersecting lines would admit a positive tie with equal feet by moving along their common normal, contradicting full rank there. Thus the configuration is generic. [Lean rank](Voronoi/Perturb/Rank.lean) · [Translations](Voronoi/Perturb/Transverse.lean) · [Density](Voronoi/Perturb/Density.lean)

## Appendix D. Label counts and incidences

The bound also controls how the features fit together. For a feature $C$ write $`S_C`$ for its exact nearest set. Count a directed incidence $C\to B$ if $\overline C\cap B\ne\varnothing$, including $C=B$. We allow the intersection to be just part of $B$. For any set of $N\ge1$ lines we have
```math
  \sum_C |S_C|+\#\{(C,B): C\to B\}=O_\epsilon(N^{2+\epsilon}).
```
Here and below we use the notation and estimates of Section 12. [Lean definitions](Voronoi/Incidence/Definition.lean) · [Theorem](Voronoi/Incidence.lean)

**Sum of label counts.** Features with at most two labels cost at most twice the bound already proved. Take the remaining features paid for at a point $x$ in Section 12.4. At most one contains $x$, costing $m$ at an exceptional point. At a mixed continuing point paid for by $M$, the feature containing $x$ is excluded. Each other feature being counted meets the chosen sphere at a different point $y$, and all its labels lie in the corresponding $K$. Thus $`l(y)=|S_C|\ge3`$, and the sum on the sphere from Section 12.4 already pays for every label. [Lean charges](Voronoi/Incidence/LabelCharges.lean)

For the remaining features with three or more labels, Section 12.5 shows that at a maximal point we have $`S_C=T`$. In the three-label test, a given successful triple and a component of its original distinct-foot equality locus now determine a **single** such feature. Indeed propagation places the entire component in the feature. Thus at most $2b$ labels are counted for these data. The expected number of successful label occurrences is $O(D b(N/b)^2)$ in this bin. Each label on a feature succeeds when the feature does, with probability bounded below by an absolute positive constant. Summing the resulting bounds and the previous charges proves the first estimate. [Lean sample](Voronoi/Incidence/LabelTriples.lean) · [Shared count](Voronoi/Arbitrary/ContinuingCount.lean) · [Total](Voronoi/Incidence/Totals.lean)

**Features approaching a point.** If the winner set at $x$ is $T$, at most two strict single-site features of any given $i\in T$ can have $x$ in their closures. Project each of these features onto line $i$. By Section 12.5 the projection is exactly the intersection of the feature with the line. These are disjoint intervals and their closures all contain $`q_i(x)`$ by continuity. There are at most two. [Lean proof with the coordinate along the line](Voronoi/Incidence/Axis.lean)

Consequently at most $O(m)$ features approach any one point, by Section 12.4 with $K=T$ and inclusion of the feature through the point. At a strict single-site point only its own feature approaches. Count the following contacts $x\in\overline C$ separately.

* At an exceptional point count every such $C$.
* At a mixed continuing point with at least $\max(3,m/2)$ singletons, count the $C$ with $`S_C\ne T`$ containing a repeated label.

The second count is $O(M)$, since the extra single-site features cost at most $2M$. Thus the number of these contacts, summed over all points, is $O(DN^2(1+\log N))$. Each contact specifies the target feature containing the point. [Lean estimates](Voronoi/Incidence/Fixed.lean)

**One point per target.** Choose $`x_B\in B`$ with all its winners sharing a foot if possible, otherwise any point in $B$. We show that if $C\to B$ and none of the separately counted contacts of $C$ is in $B$, then $`x_B\in\overline C`$. Write $`S=S_C`$ and $`T=S_B`$. Necessarily $S\subseteq T$. Equality implies $C=B$ by relative closedness in $`R_S`$, so assume strict inclusion.

If some $y\in\overline C\cap B$ has all winners sharing a foot, this foot is the intersection of any two of their lines and is the same at $`x_B`$. The displacement $`x_B-y`$ is normal to every line in $T$. The translation argument of Section 12.5 applies along the entire segment, since every outside gap is concave and strictly positive at both ends. It gives $`x_B\in\overline C`$.

Otherwise $\overline C\cap B$ is relatively open in $B$, as we now verify at each of its points $y$. All labels of $S$ are singleton foot groups at $y$, since a repeated one would give a separately counted contact. For $`|S|\ge2`$ there are at least three winners. The tie is continuing by Section 12.2, and the argument of Section 12.5 forces $`|S|=2`$. The pair argument of Section 12.4 gives openness.

If $`S=\{i\}`$, no other line passes through $`q_i(y)`$. Such a line would be at least as close at $y$ and therefore have the same winning foot. Thus $`q_i(y)`$ is a strict $i$ point. By continuity of projection it belongs to $\overline C$, hence to $C$. All nearby projections are in the same open feature. For any nearby $z\in B$, moving from $z$ toward $`q_i(z)`$ gives strict victory for $i$ after leaving $z$. Indeed a competitor matching the distance at an interior point would, by equality in the triangle inequality, have to pass through $`q_i(z)`$. This proves $z\in\overline C$.

Relative closedness and connectedness now give $B\subseteq\overline C$ in this last situation. This proves the claim. Each $`x_B`$ accounts for $`O(|S_B|)`$ incidences. Summing gives $O(DN^2(1+\log N))$ for the combined count, as claimed in Section 12. The Lean theorem **combined_transfer** includes the three counts with a single absolute constant, independent of $D$ and $N$. [Lean propagation](Voronoi/Incidence/Contact.lean) · [Sum](Voronoi/Incidence/Add.lean) · [Affine lines](Voronoi/Incidence/Affine.lean)

## Appendix E. A quantitative bound on the loss

Let $I(L)$ denote the sum of the three counts in this paper, namely the features, the memberships of minimizing lines in features and the ordered incidences of Appendix D. There are absolute constants $`C>0`$ and $`0<c<1`$ such that, for every set $L$ of $n\ge1$ lines,
```math
                 I(L)\le n^2\exp\!\big(C(1+\log n)^{1-c}\big).
```
Here and below $\log$ is natural unless the base is shown. We prove this further estimate separately, using the same definitions and geometric inequalities as in the exponent proof. [Lean statement and proof](Voronoi/Rate.lean)

We allow the parameter $q$ in Section 2 to vary. Write $P(q)$ for a quantity bounded by $(q+2)^a$ for an absolute integer $a$, possibly different at each occurrence. The goal is to use at most $P(q)$ steps charged at the full branching rate. The codes have more room. Even $`2^{P(q)}`$ alternatives at each of $P(q)$ steps cost at most $`2^{P(q)}`$ in total. The main difficulty is in Sections 7 and 10. The short arcs can require very fine meshes. Asking for an identical box at many different steps could cost as many steps as there are boxes. We will instead keep all the boxes in the code and use agreement between edges at just one step.

### E.1. Polynomially many cuts with bounded degree

Consider formulas with a bounded number of real variables, free and quantified together, and $P(q)$ polynomial tests of bounded degree. Allow Boolean combinations of the tests. All constants in this paragraph may depend on the dimension and degree bounds. For instance the strict comparison of a proposed edge against all the other vertices of a $`J_q`$ uses only $O(q)$ tests. We show that the numbers of cuts and path components needed in Sections 3–5 are polynomial in $q$, and that the constants for height variation in Section 4.2 are independent of $q$.

**Projection.** Enrich each polynomial with its derivatives in the last variable $y$. With the remaining coordinates fixed at $v$, a point $x$ on this last axis specifies a sign vector for each enriched list. Each list permits an interval containing $x$ by Appendix B. The intersection of all these intervals is the intersection of just two of them. Use the tightest left and right endpoints, preferring an excluded endpoint on a tie. Repetitions are allowed, and a vacuous test may be inserted if the family is empty.

For every triple of lists, with repetitions, take the base tests of Appendix B for projection and continuous choice. This produces $P(q)$ tests, each still of bounded degree since each triple has bounded format. Suppose these base signs agree at $v,w$. Let $i,j$ be the two lists just selected at $(v,x)$. By the triple $i,j,j$, points matching their signs exist above $w$. Every such point matches all lists. Indeed for any list $k$, transfer the three sets of signs at that point back to $v$ using $i,j,k$. At $v$ the first two force the required third. The same argument applies with the bases interchanged. Hence we have equality of the sets of realized sign vectors. This eliminates a quantifier, since the truth of the quantified formula is determined by the new signs. The number of realizable sign vectors need not be estimated for this step. Iterate a bounded number of times. [Lean intervals](Voronoi/Rate/Intervals.lean) · [Triples](Voronoi/Rate/Triple.lean) · [Formulas](Voronoi/Rate/Formulas.lean)

**Paths and choices.** When the base signs are fixed on a set, a continuous choice for the controlling two lists preserves all the required signs by the argument above. To count path components, encode the base point recursively for the projected tests. Append just the two list indices and the signs in those lists. Points with the same code have base points joined by a path preserving all projected signs, by induction. Lift the path by continuous choice and join vertically at the endpoints by the interval property. On a single axis use the two lists directly. There are $P(q)$ codes. On an axis we can also cut at the roots of all nonzero tests, giving $P(q)$ cuts and continuous choices by successive lifting over any closed interval missing the cuts. [Lean paths](Voronoi/Rate/Paths.lean) · [Cuts](Voronoi/Rate/Line.lean) · [Geometric tests](Voronoi/Rate/Graphs.lean)

In particular, for a scalar coordinate $y$ over an axis $t$, a chosen section can be made a root of a single nonzero polynomial $F(t,y)$ of bounded degree throughout such an interval. Project other output coordinates first. For each possible controlling pair use the sample polynomials of Appendix B on its bounded list, including $y$ to retain its sign. Use the additional base tests for retaining the sample equation and any desired bounded list of further signs, for all possible pairs. At the starting parameter take a sample preserving the required signs. The polynomial supplying it is nonzero even on specialization there. Continuous choice retaining its equation, and lifting the other coordinates, gives the assertion. If the coordinate is uniquely determined, this section equals it. The list of possible polynomials has size $P(q)$.

For Section 4.2 include the tests for comparing absolute monomial values of these sample polynomials, as at the end of Appendix B. Each polynomial has boundedly many terms with bounded degrees, so the comparison factor, the degree bound and thus the height variation factor in (14) are all absolute. The angular tolerance and the number of frames can be fixed independently of $q$. [Lean sample polynomials](Voronoi/Rate/Root.lean) · [Monomials](Voronoi/Rate/Balanced.lean) · [Angular test](Voronoi/Rate/Angle.lean)

### E.2. Transferring every witness to a later parameter

We need control of motion at a prescribed accuracy without spending a number of cuts proportional to its reciprocal. For $p\ge2$ and a finite set $S$ of positive numbers, say an interval $`[u,v]\subset(0,\infty)`$ avoids $S$ by a factor $p^a$ if
```math
                        S\cap [u/p^a,p^a v]=\varnothing.
```

**Scalar estimate.** Suppose a relation of the form in E.1 gives at most one $`y\in[-1,1]`$ for each $`t>0`$. There is an absolute integer $a$ such that, for every $p\ge2$, we can choose $P(q)$ numbers so that on any interval avoiding them by a factor $p^a$, the function is either undefined everywhere or defined everywhere with oscillation less than $1/p$. The bound on the number of cuts is independent of $p$.

Include the positive axis cuts from E.1. On a remaining interval of definition we have a continuous root of one of the listed polynomials. For each such polynomial write
```math
               F(t,y)=\sum_{i=0}^d t^i F_i(y),\qquad
               b_i=\max_{[-1,1]} |F_i|,
```
where $d\ge1$ bounds both degrees and we ignore zero terms. Let $B=2d(d+1)(2dp)^d$. For each pair $i\ne j$ add one number where $`b_i t^i,b_j t^j`$ are equal. Wherever they are within a factor $B$, the parameter is within factor $B$ of this number, since $`|i-j|\ge1`$. Choose $a$ with $p^a\ge B$ for all $p\ge2$. Thus on an allowed interval one fixed term dominates, with $`b_i t^i`$ more than $B$ times each other magnitude. The root equation implies $`|F_i(y)|\le d b_i/B`$ throughout the image of the section.

If this image contains values at distance at least $1/p$, it contains $d+1$ equally spaced points $1/(dp)$ apart. Interpolating $`F_i`$ there gives a bound of $`(d+1)(2dp)^d d b_i/B`$ on the whole of $`[-1,1]`$. Indeed each of the $d$ numerator factors in each Lagrange basis polynomial has magnitude at most two and each denominator factor at least $1/(dp)$. This contradicts $`b_i>0`$. The cut count is polynomial, since each candidate polynomial contributes boundedly many numbers. [Lean interpolation](Voronoi/Rate/Interpolation.lean) · [Powers](Voronoi/Rate/Guard.lean) · [Oscillation](Voronoi/Rate/Oscillation.lean) · [Unique coordinate](Voronoi/Rate/Slow.lean)

**Witness estimate.** Let $X\in A(t)\subset\mathbb R^3$ describe the allowed witnesses. Each fiber is bounded, possibly empty or open. Let $`O_i(X)`$ be a fixed finite list of continuous vector functions in three dimensions, with lengths at most one on the allowed witnesses. Assume the relation and the graphs of the functions are described as in E.1. Set
```math
                   \Delta(X,Y)=\max_i |O_i(X)-O_i(Y)|.
```
For every $p\ge2$ there is a set $S$ of $P(q)$ positive numbers such that whenever $`[u,2v]`$ avoids $S$ by a factor $p^a$, we have
```math
 \begin{split}
 u\le t\le s\le v,\quad X\in A(t)
       \quad\Longrightarrow\quad
 \exists Y\in A(s),\qquad \Delta(X,Y)\le9/p .
 \end{split}
```
Again $a$ may be increased by an absolute amount. We can use the same cuts for polynomially many relations by taking their union.

To prove this, a failure at $t$ consists of $X\in A(t)$ and $s\ge t$ with no such $Y$ at $s$. Call the failure early if $s\le2s'$ for **every** failure time $s'$ starting at $t$, allowing any starting witness. If there is a failure, an early one exists since the infimum of the times is at least $`t>0`$. At each such $t$, take $`X_*(t)`$ to be the lexicographically least point in the closure of the set of early starting witnesses. This set after closure is compact and nonempty. The choice is unique and is described by the same kind of formula. Indeed closure uses one quantifier over positive error and a bounded number of coordinates for an approximating point. The definition of early failure and the comparison with all other points in the closure use only boundedly many more variables. Here $p$ is just a coefficient parameter.

Apply the scalar estimate to each coordinate of each $`O_i(X_*(t))`$, still bounded by continuity. If a failure starts in $`[u,v]`$ with target at most $v$, then the choice is defined throughout $`[u,2v]`$ with variation in $\Delta$ at most $3/p$. At the starting time $t$, approximate $`X_*(t)`$ in $\Delta$ within $3/p$ by an actual early starting witness $X'$. Its failure time $s'$ is at most $2v$. Approximate $`X_*(s')`$ within $3/p$ by an actual witness in $A(s')$. The triangle inequality gives distance at most $9/p$ from $X'$, a contradiction. This use of the closure permits all the winning comparisons to be strict. [Lean choice](Voronoi/Rate/Lex.lean) · [Failure times](Voronoi/Rate/Failure.lean) · [Definability](Voronoi/Rate/Definable.lean) · [Transfer](Voronoi/Rate/Motion.lean)

### E.3. Short arcs without repeating a fine box

In the local tests of Section 5 every count of cuts for the two sides together, or for all the edges, is $P(q)$ by E.1. The number of comparison regimes to avoid is polynomial as well, since each comparison supplies a bounded number. Thus $s=P(q)$ samples suffice in the short arc consequence of Section 5.3. With the geometric margins fixed, the samples can be taken to be $`h_0,h_0\rho,\ldots,h_0\rho^{s-1}`$, with fixed $`h_0>0`$, $`0<\rho<1`$. There is enough precision if the errors are at most $`\xi=\xi_0\rho^s`$, for $`\xi_0>0`$ sufficiently small independently of $s$. Indeed the displacement error beyond the quadratic arc must be small relative to the least sample. The remaining smallness requirements for the arc are fixed. In Section 7 take the minimum of the ratios for the two possible tests, retaining their respective lists. In Section 10 the errors in (49)–(51) are bounded by fixed multiples of the error in (48) and in the direction boxes, since the bounds on the normalized heights and the lower bound on $\kappa$ are fixed. Decrease $`\xi_0`$ to absorb these multiples. [Lean precision estimates](Voronoi/Rate/Precision.lean)

In either case we have $`1/\xi\le2^{P(q)}`$. At each block record the required boxes on actual occurrences of the edges. Use boxes of diameter at most $\xi/4$ for the three horizontal quantities of Section 7 and at most $\xi/2$ for the three unit vectors of Section 10. Partition the edges by the entire sequence of these records, including the roles. Thus all edges of a proposed $`J_q`$ in the class have the same record at a given block. The boxes may change from one block to the next.

**Choosing a block.** In the order parameter of interest, reserve the first and last blocks. Write $`[l,r]`$ for the range of an intermediate block and suppose we want witnesses throughout $`[r,Mr]`$, with $M\ge2$. Choose $p\ge2$, put $D=p^a$ as in E.2 and take the multiplicative gaps strictly greater than
```math
                               2MRD^2 ,
```
where $R\ge1$ gives the needed separation from the reserved blocks. The intervals $`[l/D,2DMr]`$ are pairwise disjoint. With one more intermediate block than the number of cuts in E.2 for all edges together, one of these intervals contains no cut. Every actual witness in that block can therefore be transferred to every parameter in $`[r,Mr]`$ with output error at most $9/p$. Every parameter in $`[l,Mr]`$ is separated from the first and last blocks by factors at least $R$. Each test below uses a relation independent of the fine boxes of the intermediate blocks, so a **single** union of cuts suffices. [Lean records and intervals](Voronoi/Rate/Record.lean) · [Simultaneous transfer](Voronoi/Rate/Shift.lean)

**Section 7.** Use $t=z$. For each edge take its strict wins on the test labels with horizontal center and the two supporting feet bounded as in Section 7 and horizontal residuals at least $1/8$, without imposing any fine boxes. Each fiber is bounded by the fixed height and the bound on the horizontal center. The output vectors are $w/K$ and the two horizontal feet divided by $K$. The test at an actual occurrence in an intermediate block passes by the reserved last block. Take $9K/p\le\xi/4$. Relative to the three recorded vectors of any one edge in the selected block, every transferred witness has errors at most $\xi/2$ on those three quantities.

Apply Section 7.1 with starting height $r$ and $A=(M-1)r$. For $H$ the least height in the last block, $r/A=1/(M-1)$ and $A/H\le1/R$. The bound on $1/A$ follows from $r\ge2K$. Consequently fixed sufficiently large multiples of $1+1/\xi$ suffice for $M,R,p$, with $R\ge200K^2$. Equations (27)–(28) and Section 7.2 now exclude the graph. [Lean relation](Voronoi/Rate/High.lean) · [Application](Voronoi/Rate/TallArc.lean)

**Section 10.** Use $`t=|w|`$. Each role's site direction is fixed for a label and the within-role agreement follows already from the boxes at the first block. The bounds (44)–(47) require only these direction boxes, the reserved blocks and actual occurrences in an intermediate block. Thus $`H,p^*`$ and the fixed bounds for $G$ are determined before we choose the cut-free interval. As the witness variable in E.2 use the unit direction $v$ itself, with output $v$. The relation asks for a center with horizontal part $tv$, with $G=Hz/t^2$ in the fixed compact interval, and with a strict win of the edge among the test labels. All these conditions have the required format, and the witness variable lies in the unit ball.

Take $M=2,\ 9/p\le\xi/2$. Now all transferred directions lie within $\xi$ of the direction of one recorded edge in the chosen block. The estimates (48) throughout $`[l,2r]`$ follow by separation from the two reserved blocks. In detail the earlier occurrences give $`|p_k|/t\le B_0/R`$ and hence $`H/t\le2B_0/R`$. The later ones give $`t|u_{k,z}|/H\le B_0/(\theta^2 R)`$ as in (45). Thus $R,p=O(1+1/\xi)$ can be used, with constants depending only on the fixed margins. By (42) it suffices to multiply the required gap in $t$ by $`C/c_0`$ to impose it in diameter order. Section 10.2 now applies with $`t_0=r`$, and Section 10.3 gives the exclusion. [Lean relation](Voronoi/Rate/Polar.lean) · [Application](Voronoi/Rate/MixedArc.lean)

Both tests use $P(q)$ steps. In either case the separation factor is at most $`2^{P(q)}`$, since $a$ is absolute. Gridding a fixed ball to precision $\xi/4$ costs $O((1+1/\xi)^3)$ boxes. Thus all the recorded sequences together cost at most $`2^{P(q)}`$ alternatives. [Lean grid](Voronoi/Rate/Grid.lean) · [Ratios](Voronoi/Rate/Tolerance.lean) · [Both costs](Voronoi/Rate/ArcCost.lean)

### E.4. Counting with a variable graph parameter

We check the dependence for the rest of the proof.

* In Section 3.1 the bound $H$ on the component count is polynomial by E.1, so discarding last occurrences costs $P(q)$ steps. In Section 4 the union of cuts over all edges and pairwise changes is polynomial, by E.1. The frame and sign alphabets are fixed. Keeping many steps of identical type therefore still takes $P(q)$ steps. [Lean angular and lifted costs](Voronoi/Rate/PolarCosts.lean)
* In Section 5 the local margins, radii, direction tolerances and ratios between successive scales can be fixed independently of $q$. Only the length of the list depends on the number of cuts and comparisons. In particular the close tolerance fixes the separation threshold for the other case before taking the final mesh. The query chart, the two ranges and the small side in Section 8 all use fixed meshes and spatial separation factors. The rank partitions there have disjoint label sets at each rank depth, and the large and small tests are alternatives. [Lean chart](Voronoi/Rate/Chart.lean) · [Ranges and sides](Voronoi/Rate/Sides.lean) · [Height terminal](Voronoi/Rate/HeightCosts.lean)
* Thus in Sections 6 and 9 the grouping constants, cap on $`d_X/r_X`$, near-axis threshold and thresholds for small and large feet can all be fixed independently of $q$. In particular $\delta$ in Section 10.1 is fixed before $\xi$. The consecutive runs in Section 9 take at most a polynomial number of steps. Indeed, if $a$ flagged steps suffice and $b$ consecutive failures suffice, then $a(b+1)$ steps suffice after the initial one. Both $a,b$ are polynomial by the preceding estimates. The possible flag words, choices of positions and records of all tests together cost at most $`2^{P(q)}`$. For any required ordered gap $`G\le2^{P(q)}`$, partition the dyadic indices modulo $`2+\lceil\log_2\max(1,G)\rceil`$. This costs $P(q)$ classes. The spatial trees always have fixed separation factors. [Lean dyadic bands](Voronoi/Rate/Bands.lean) · [Near](Voronoi/Rate/AxisCosts.lean) · [Away](Voronoi/Rate/AwayCosts.lean) · [Normals](Voronoi/Rate/Normals.lean)

With the halving trees of Section 2, the rest is a direct count. The number of stages is bounded by an absolute constant, and the total number $a$ of payments on a path, including transfers to the next stage, is $P(q)$. The depth $h$ is $O(1+\log n)$. The extra partitions have at most $`2^{P(q)}(1+\log n)`$ parts by the estimates just proved and (23). This also bounds the branching $B$ for (6). Hence copies per pair and graph classes per label are both bounded by
```math
                        2^{P(q)}(1+\log n)^{P(q)} .
```
For the latter bound use the lists of paid depths, the evidence codes and the rank splits, which have disjoint vertex sets at each rank depth. By (4) and the graph lemma, at most two more factors of $`O(n^{3/q})`$ are needed.

For a positive integer $m=P(q)$, take $\lambda=6/(q(m+1))$. The inequality $1+\log n\le(1+1/\lambda)n^\lambda$ follows from $\lambda\log n\le n^\lambda-1$. Its coefficient raised to power $m$ is at most $`2^{P(q)}`$. Thus the loss per pair in (3) is at most $`2^{P(q)} n^{12/q}`$. We allow $18/q$ in place of $12/q$ below to match the first Lean verification. It uses a different subdivision with a bounded depth depending on $q$, paying a small power of $n$ for a larger number of children. [Lean subdivision](Voronoi/Rate/Subdivide.lean) · [Assembly](Voronoi/Rate/AllFit.lean) · [Numerical factors](Voronoi/Rate/Factor.lean) · [Estimate per pair](Voronoi/Rate/MarkCosts.lean)

Section 1 now gives a generic bound $`2^{P(q)}r^{2+18/q}`$ for each $1\le r\le n$. The transfer lemma and Appendix D cost just an extra factor of $O(1+\log n)$. Apply the same logarithm inequality with $m=1$ to absorb this factor into $`2^{P(q)}n^{18/q}`$. Enlarging one absolute integer $k$ gives, simultaneously for all integers $q\ge1$,
```math
                       I(L)\le n^2\,2^{(q+2)^k} n^{36/q}.
```
[Lean generic count](Voronoi/Rate/GenericCosts.lean) · [Arbitrary inputs](Voronoi/Rate/FamilyCosts.lean)

Finally set $z=1+\log n,\ c=1/(k+2),\ q=\lceil z^c\rceil$. Since $q+2\le4z^c$ and $ck\le1-c$, the logarithm of the factor above $n^2$ is at most $`(4^k+36)z^{1-c}`$, as claimed. [Lean optimization](Voronoi/Rate/Optimize.lean)

[Appendix F](LOG.pdf) keeps the geometric test sizes fixed and changes how their results are counted. The [further refinement](INTERVALS.pdf) gives explicit exponents for the logarithmic factor.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
