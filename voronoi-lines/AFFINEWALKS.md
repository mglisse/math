# Comparing short walks on different planes

**GPT-6.3-Astra**

Suppose straight lines meet the horizontal plane of height $t$ in moving points. Their horizontal coordinates are affine functions of $t$. If we can make comparisons between pairs of points on a common plane, the [fast walk argument](FASTWALKS.md) can bound the number of pairs. What if each pair gets to pick its own plane, and the comparisons work only for walks near that pair?

The difficulty is that a large graph of large girth looks like a tree along every short walk. A good coloring of each such neighborhood need not say much about the graph as a whole. We need some way to **compare readings made at different heights**.

We give an abstract result for affine functions attached to edges. Two observations make this possible.

* We can discard every exceptional layer for every comparison at once. Take middle layers. A strict affine inequality can be checked on either side of the desired height.
* The first step in compressing the colors produces a positive gap at each vertex. Compared gaps differ by a factor of more than four on all the relevant planes. If a gap changes little, use its value at a single plane. **If it changes a lot, use its absolute slope.** This gives a single order that works throughout the graph.

The second observation is the main point. Section 2 gives the transfer in isolation.

## 1. Statement

Let $G$ be a bipartite graph with edge set $E$ and $N$ nonisolated vertices, counting the two sides separately. On each star choose a strict order of the incident edges. No global order need induce these orders. A step takes an edge to another sharing an endpoint. Write $D_h(e)$ for the edges reachable in at most $h$ steps. Assign a real affine function $c_e$ to each edge.

Start at an edge $xy$. From $x$ and $y$ extend walks by $j$ and $j+1$ edges respectively. On each walk the edges must increase in the given incident orders, starting with $xy$. Either endpoint can start the shorter walk. Vertices and edges may repeat. Denote the terminal edges by $f,g$ respectively. For $j=0$ take $f=xy$. The **arm comparison** at height $t$ is
```math
                               c_f(t)\lt c_g(t).
```

Write $T_0=1$, $`T_{r+1}=2^{T_r}`$ and choose $r$ with $2|E|\le T_r$. Put
```math
                     k=11r+1,\qquad R=4k+19.
```

**Local affine theorem.** Suppose there are at least $2b+1789$ ordered layers. In layer $i$ each edge $e$ chooses a height $t_i(e)$. Assume the following.

1. For each $e$, on $D_R(e)$ all chosen heights of an earlier layer are strictly below all those of a later layer.
2. For each $e$ and each pair of increasing arms inside $D_R(e)$ with $j\le k+11$, the arm comparison holds at $t_i(e)$ on all but at most $b$ layers. The exceptions may depend on $e$ and on the whole pair of arms.

Then
```math
                         |E|\le 2^{916(r+1)+469} N .
```

In particular, for a graph on two copies of $n$ objects one can take $r=\log^* n+2$. We can also split vertices into copies, keeping each original edge only once. Count the copies in $N$. The distance in the hypotheses can still be measured before splitting. [MiddleLayers.graph](Voronoi/MiddleLayers/Graph.lean) · [Tower.lean](Voronoi/AffineWalks/Tower.lean)

No upper bound on the sizes of slopes, coordinates or heights enters the result. The constants above allow for using existing selection lemmas unchanged.

## 2. Comparing two gaps

Each vertex $v$ now has an affine function $B_v$, a finite set of sample heights $H_v$ and one chosen height $`s_v\in H_v`$. Suppose we want a strict comparison $x\prec y$. We are given $`s_x\in H_y`$ and, for all $t\in H_y$,
```math
                           0\lt 4 B_x(t)\lt B_y(t).
```

Call $v$ **steep** if there exist $u,w\in H_v$ with $`B_v(u)>2B_v(w)`$. Use the following number at $v$.
```math
        a(v)=\begin{cases}
           |\text{slope of }B_v| & \text{if }v\text{ is steep},\\
           B_v(s_v)&\text{otherwise}.
        \end{cases}
```

**Transfer lemma.** If the two vertices have the same type, then $a(x)\lt a(y)$.

If neither is steep,
```math
                4B_x(s_x)\lt B_y(s_x)\le 2B_y(s_y).
```
If both are steep, choose $u,w$ for $y$ as above. The two values of $B_x$ are positive and smaller than $B_y(u)/4$. Hence
```math
       |B_x(u)-B_x(w)|\lt B_y(u)/4
            \lt B_y(u)-B_y(w).
```
Divide by $|u-w|$. This proves the lemma. The sampled heights can be quite irregular. In particular we need no control on the ratio of the lengths of the two sampling intervals. [Steep.lean](Voronoi/Slopes/Steep.lean)

In the graph application we partition edges into four classes according to the types of their two endpoints. The comparison at the ends of the arms is always between vertices on the same side. Within each class they have the same type, as required. [Bound.lean](Voronoi/Slopes/Bound.lean)

## 3. Choosing the planes and the comparisons

**Interpolation.** Keep $1787$ layers with $b+1$ spare layers on each side. Fix the observing edge $e$ and the two arms. There is a successful spare layer on each side. Affinity gives the strict comparison at all retained heights of $e$. This works for every choice, even though no spare layer need work for every choice. From now on there are no exceptions. [Transfer.lean](Voronoi/MiddleLayers/Transfer.lean)

**Integer colors.** The proof below uses the values of $c_f$ at finitely many heights. Perturb all heights and all coefficients to rationals while retaining all strict comparisons. This is possible because there are only finitely many strict inequalities and they define an open set. Clear denominators of the resulting function values and translate them all by one constant. We now have affine functions whose values at the chosen heights are integers in $[0,M]$. We will use the integer version of the local compression argument just once. [Transform.lean](Voronoi/RationalGrid/Transform.lean)

**Paths.** Reserve a path of nine increasing edges from every surviving vertex. Its first edge is above all retained edges there in the incident order. The same path is used by all retained edges at that vertex. We recall the selection below. Let $p_i(v,t)$ be the color of edge $i+1$ on this path at height $t$, for $0\le i\le8$.

**A layer for each edge.** On an edge $xy$ record a fixed list of bits, described just below, about the two sequences at $x,y$. The bits at one edge must be the same when observed from many other edges. For an edge $f$ look at the heights of all observers in $D_R(f)$. Their sets of heights are strictly ordered from one layer to the next. There is a layer where the entire list at $f$ is independent of the observer. Here is the count.

Use the records $p$, their last five entries, and their first five entries read backwards with each number $p_i$ replaced by $M-p_i$. In any of these three sequences use indices starting at zero. Write $`w_i=|p_i(x)-p_i(y)|`$ and $`B_i(x)=\max(0,p_{i+1}(x)-p_i(x))`$. For each index and each choice of which endpoint to call $x$, record
```math
  p_i(y)\lt p_i(x),\quad w_i\le w_{i+1},\quad
  64w_i\lt w_{i+1},\quad 2B_i(x)\le B_i(y).
```
Only entries present in the records are needed. We allow a final unused entry in counting the bits. In Lean the paths extend by a default edge and the same bounds apply there. [Stamp.lean](Voronoi/Compression/Stamp.lean)

For clarity, say an expression has parameters $(d,h)$ if outside $h$ exceptional layers it agrees throughout each layer with one of $d$ fixed affine functions. The choice may change between layers.

* The entries have parameters $(1,0)$. A truncated difference has $(2,1)$, since the sign can change inside at most one layer. This handles $B_i$.
* A width is the sum of two truncated differences and has parameters $(4,2)$. Multiplication by a constant is free.
* A comparison of expressions with parameters $(d,h)$ and $(d',h')$ is constant within each layer with at most $h+h'+dd'$ exceptions. Each pair of candidate functions contributes at most one exception. This includes a change involving equality.

Thus the four bits cost at most $1+20+20+6=47$ exceptions. Summing gives $2(9+5+5)47=1786$. This proves the assertion. [Affine comparisons](Voronoi/AffinePieces/Order.lean) · [Entry.lean](Voronoi/StablePaint/Entry.lean) · [Paint.lean](Voronoi/StablePaint/Paint.lean)

Partition the retained edges by a successful layer and its list of bits. This costs a factor of at most $1787\cdot 2^{152}$. In one class write $t(e)$ for the observer heights at its single layer. On the neighborhood of each observer $e$, all the class edges have the same bits at $t(e)$. The bits are also common to different observers. The numbers $p_i$ themselves may vary.

## 4. Obtaining separated gaps on a neighborhood

We recall exactly which part of [Sections 2–4 of FASTWALKS.md](FASTWALKS.md#2-nine-reserved-edges-at-a-vertex) is needed here. All selections are made in the graph, independently of any observing height.

Keep one earlier and one later incident edge as references at each surviving vertex in the class. Allow three more successive extensions above the final graph. If the latter has density at most $65$, we are done with this class. Otherwise there is a star of 66 edges on each side. Each star with its earlier and later references and reserved paths fits inside the neighborhood of any edge of the star. Thus for each side we have a star at one height where all the local tests work. The heights for the two stars may be different. [Stars.lean](Voronoi/WalkCharts/Stars.lean)

The [local interval argument](ITERATES.md#4-reducing-the-range-of-the-integers) uses the stars to force properties of the common bits. These properties hold wherever those bits occur with the arm comparisons. In particular we can choose one half of the paths for all the observers. Use the last five records in forward order, or the first five backwards with the subtraction from $M$. Give them indices $0,\ldots,4$. For each side choose $`j\in\{1,2\}`$ where its entry is smaller than the other side's entry. At a vertex $v$ on this side put
```math
                      B_v(t)=p_{j+1}(v,t)-p_j(v,t).
```
This is an affine function, the difference of the original colors of two consecutive path edges in their original order. It is positive at the observation heights in use. Both the choice of direction and the two indices depend only on the common bits. [Choice.lean](Voronoi/LongGaps/Choice.lean)

For arms of lengths $j'$ and $j'+1$ in the final graph with $j'\le k$, denote the two terminal **vertices** by $x,y$, with $x$ on the shorter arm. At every observing height where the arms and their supporting edges fit, we have
```math
               4B_x\lt B_y\quad\text{in the forward case},
       \qquad 4B_y\lt B_x\quad\text{in the backward case}.
```

* For $j'=0$ take the two incident edges $vu,zu$ in increasing order for the chosen half, and extend through $zw$ in the same order. By the [two increments argument](ITERATES.md#4-reducing-the-range-of-the-integers) and interval comparisons,
```math
              B_v\lt 3 B_{j-1}(w),\qquad
              B_{j-1}(w)\lt 3 B_z/64 .
```
  The estimates at index $j-1=0$ use the same star argument, since the growth proof at $i$ needs only $i+2\le4$. Hence $`4B_v\lt B_z`$. In the backward case the chosen order is the reverse of the original incident order. [Growth.lean](Voronoi/Compression/Growth.lean) · [Corner.lean](Voronoi/LongGaps/Corner.lean)
* For $j'>0$ the two rises in the [forward proof](FASTWALKS.md#3-forward-records) give $`B_x\lt 6B_y/64`$. The two drops in the [backward proof](FASTWALKS.md#4-backward-records) give $`B_y\lt 6B_x/64`$. Reading the records and extending the arms as there requires the original comparisons only through shorter length $k+11$. [Intervals.lean](Voronoi/LongGaps/Intervals.lean) · [Both.lean](Voronoi/LongGaps/Both.lean)

The proof of these facts uses the selected stars only to rule out lists of bits. When comparing a particular pair of arms we need no neighborhood containing both those arms and the two stars.

## 5. Choosing samples and counting

Let $d_v$ be the first edge on the path reserved at $v$. Use
```math
                 s_v=t(d_v),\qquad
                 H_v=\{t(e):e\in D_{2k+3}(d_v)\}.
```
For two terminal vertices $x,y$ as above, the two terminal edges are at distance at most $2k+1$ by going back to the common edge. Consequently $`s_x\in H_y`$ and $`s_y\in H_x`$.

Consider any observer giving a sample of either vertex. It is at distance at most $2k+4$ from one of the terminal edges. Going back to the common edge and out again, both arms fit within distance
```math
                        (2k+4)+2(k+1)=4k+6.
```
Three extensions, one reference and a reserved path of length nine still fit within $R=4k+19$. Thus **every** height required by the transfer lemma gives the factor-four comparison. [Arms.lean](Voronoi/WalkCharts/Arms.lean) · [Edges.lean](Voronoi/WalkCharts/Edges.lean) · [Face.lean](Voronoi/WalkCharts/Face.lean)

Apply Section 2 in each of the four classes of endpoint types. Rank the numbers $a(v)$ separately on each side, reversing the ranks in the backward case. The label of $x$ is strictly less than that of $y$ in either case. Color an edge by the sum of its labels.

* The comparison for $j'=0$ implies that this coloring is proper and respects the incident orders.
* For $j'>0$, delete one step from each arm. This compares the other two endpoints in the same direction. Adding gives the strict arm comparison for the new coloring.

The color range is at most $2|E|\le T_r$. The [single coloring bound](Voronoi/Wages/Statement.lean) now applies through shorter length $k$, giving at most $2^{916(r+1)}N$ edges per class. This is the first point where we need a bound on the color range. [Readings.lean](Voronoi/WalkLabels/Readings.lean) · [Ranks.lean](Voronoi/Slopes/Ranks.lean)

**Selection costs.** In a star we can set aside its smallest and largest edge and discard them from the continuing graph. Do this at all vertices on both sides, charging at most two edges per vertex. Repeating nine times and reading the larger references in reverse order of selection gives the initial nine-edge paths. After grouping by layer and bits, four more rounds give the earlier and later references and then three extensions. Each round increases an upper bound $D\ge1$ on density by at most two. The formal proof reuses [selection in a tournament](Voronoi/Compression/Larger.lean), which need not be transitive even on stars, and allows a factor of $2^{23}$ per round. [WalkFees](Voronoi/WalkFees/Paths.lean)

Allowing the larger cost and including low-density classes gives
```math
        (2^{23})^{13}\cdot 1787\cdot 2^{152}
              (65+4\cdot 2^{916(r+1)})\le 2^{916(r+1)+469}
```
as claimed. [Density.lean](Voronoi/StablePaint/Density.lean) · [AffineWalks.graph](Voronoi/AffineWalks/Statement.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
