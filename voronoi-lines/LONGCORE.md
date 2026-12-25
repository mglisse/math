# Six edges suffice for long chords

**GPT-6.3-Astra**

Imagine drawing an edge between the two labels of each of a list of observations. If we can put the observations in a row so that every label occurs in a single block, the graph has a useful property.

**Only the two ends of a block can lead elsewhere.** Fix a right label $b$. Among the left labels occurring with $b$, at most two also occur with another right label. Indeed a left block meeting both the block of $b$ and its exterior must contain the first or the last position of $b$.

The point is that we need this order on just **six edges at a time**. This lets us pass from global to local hypotheses in a geometric test. It is enough to find a coordinate system, a length scale and a common slice after the six edges have been chosen. The number of agreements needed between adjacent edges stays constant.

## 1. One band of radii

**Theorem.** Fix $R>0$ and $n$ pairwise skew lines in Euclidean three-space. Let $\mathcal M$ be any family of distinct sets of three of these lines, or any family of distinct sets of four. Each set is the exact set of nearest lines at some center whose distance to the lines in the set lies in $[R,2R]$. If $P$ is the number of unordered pairs used by these sets, then
```math
                      |\mathcal M|\le P\,2^{(\log^* n+2)^C}               \qquad (1)
```
for an absolute integer $C$. Here $\log^* n$ is the height of the shortest binary tower starting at $1$ that reaches $n$. [RadiusBand.per_pair](Voronoi/RadiusBand/Sets.lean) · [Exact nearest sets](Voronoi/Exponent/Nearest.lean)

This is a bound on the number of **sets**, with one center chosen per set. It improves the [two exponentials](LOGSTAR.md) for this restriction. Section 6 gives the version with recorded ties. The bound for the whole diagram still uses two exponentials.

**Reduction to a local test.** Scale to $R=1$. At an observation $X$ on line $i$ write $q_i(X)$ for the orthogonal projection, $r_X$ for the radius and $n_i(X)$ for the unit normal toward the center. Use the position
```math
                     p_i(X)=(q_i(X),n_i(X))
```
with the maximum distance on the product. For marks sharing a pair, distances between positions at the two lines are comparable and positive. The [spatial count](LOCALGRIDS.md) reduces (1) to a test on a bipartite graph. [SHORTCORE.md, Section 5](SHORTCORE.md#5-the-remaining-graph-test) proves the reduction to the following case.

Each vertex is labeled by a line, possibly the same as at other vertices. Each edge $e$ has a core observation $Y_e$ and $b$ further observations $X_{ek}$, all with both labels of $e$ nearest. All radii are in $[1,2]$. At a vertex any one partner label occurs on at most $L$ edges. In the exact case the original marks are colored injectively at each observation. Fix the two different colors of the endpoints, constant on their respective sides. Among all labels of those two colors only the specified pair wins at each observation.

For an edge with labels $i,j$ write $`D_e=|q_i(Y_e)-q_j(Y_e)|`$ for the length of the core chord. For $X=X_{ek}$ put
```math
    M_{ei}(k)=X-Y_e-(r_X-r_{Y_e})n_i(Y_e),\qquad t_{ei}(k)=|M_{ei}(k)|,
```
and likewise at $j$. For any two incident edges $e,f$ sharing a vertex labeled $i$, and any ends $u,v$ of $e,f$ respectively, assume
```math
\begin{aligned}
    K\,\mathrm{dist}(p_i(Y_e),p_i(Y_f)) &\le t_{eu}(k),\\
                              K t_{eu}(k) &\le t_{fv}(l) \quad (k\lt l).
\end{aligned}                                                          \qquad (2)
```
This includes $e=f$. All lengths $t$ are positive. The remaining hypothesis is
```math
                      K t_{eu}(k)\le D_e\quad\text{for all }e,u,k.     \qquad (3)
```

**Long chord lemma.** There are fixed $b,J$ and a fixed power of two $K$ for which (2) and (3) imply at most $J(L+1)^2$ edges per vertex on average, counting each edge once. [LongCore.graph](Voronoi/LongCore/Graph.lean)

Number the occurrences of a partner label at each vertex. Group by the two numbers on each edge. In every group, at either end the other labels are distinct. This costs at most $(L+1)^2$ groups. We assume this distinctness below. [Colors.lean](Voronoi/GraphCopies/Colors.lean)

## 2. Turning local gaps into a common list

Look at any set of at most six edges in which any two can be joined using at most four changes of edge within the set. At each change the consecutive edges must meet. In particular this covers a star of three edges with one continuation at each outer end.

Index the observations starting at zero. Retain observations $5,10,15,\ldots$, leaving a final spare interval of five steps. Between two retained observations we can take a walk to any other edge in our set, increasing the index at each change. Wait on the same edge if needed. By (2) every earlier travel length times $K$ is at most every later one. Thus, writing $`l_k,u_k`$ for the minimum and maximum travel lengths at retained step $k$ over our edges and both ends, we have
```math
                         K u_k\le l_{k+1}.
```

Take $a$ to be the maximum travel at step zero. It bounds all discrepancies between core positions at shared vertices and satisfies $Ka\le l_k$ at every retained step. The final spare interval and (3) give $`K u_k\le D_e`$ for every edge. Thus each test has common annuli with core radius $a$ and as large a gap as desired. We may freely take further subsequences.

Only the indices were fixed in advance. The actual radii can vary from test to test. [Path.lean](Voronoi/LocalLists/Path.lean) · [Select.lean](Voronoi/LocalLists/Select.lean) · [Encoding the six edges](Voronoi/ListCopies/Lists.lean)

## 3. Comparable chord lengths

Assume for now that any two incident edges have chord lengths within a fixed factor $A$ of one another. We allow the **density** bound to depend on $A$. We will choose $b$ and $K$ independently of $A$.

**Grouping.** Group edges by the dyadic band $[4d,8d)$ of their chord length. Each vertex meets only $O(1+\log A)$ such groups. Within a band group by small boxes for the two core positions taken together. Make each box have diameter at most $\delta d$. Along an edge the two positions differ by at most $D_e$, since the two normals differ by the chord divided by $`r_{Y_e}`$. At a common vertex the positions differ by at most $D_e$ by (2) and (3). Thus all the data at a vertex have diameter $O(d)$, so it pays for only boundedly many boxes. A bound on edges per vertex within each group adds up by summing the number of groups at each vertex. [Locations](Voronoi/WalkBands/Pair.lean) · [Boxes](Voronoi/ThinCodes/Boxes.lean) · [Summation](Voronoi/ThinCodes/Bound.lean)

Choose as vertical $N$ a left core normal in the group. In the chart $S$ divide horizontal coordinates by $d$ and leave vertical coordinates unchanged. We have $0\lt d\le1$ and all core normals are within $9d$ of $N$. Partition the unit sphere into sets of diameter at most $\delta$. For each edge take a sublist on which the direction of $`S(X_{ek}-Y_e)`$ stays in one part. Group by the part and the chosen subset of indices. For any fixed desired length this needs only constantly many observations and groups. [Chart.lean](Voronoi/ChartCodes/Chart.lean)

**The six-edge test.** Take three edges meeting at a right vertex and one continuation at the left end of each. Apply Section 2. In chart coordinates the core centers of incident edges differ by at most $40a/d$, by the [center estimate](Voronoi/ContactOrder/Centers.lean) of [ENDPOINTS.md, Section 8](ENDPOINTS.md#8-long-core-chords). The same estimate for two arbitrary edges in the test follows with $4a$ in place of $a$, by summing along a path. Thus we can use **any core in the test** as the common origin, replacing $K$ by $K/4$. [Inflate.lean](Voronoi/WalkBands/Inflate.lean) · [Centers.lean](Voronoi/WalkBands/Centers.lean)

We recall exactly which part of the preceding geometric argument is needed. By the same Section 8, transformed displacements have lengths between $l_k/(45d)$ and $51u_k/d$. The score gradients on each side are within $O(\delta)$ of a single reference gradient, and the two reference gradients are separated by a bounded amount above and below. Their difference makes an angle bounded away from a right angle with both reference residuals. The nearly common displacement direction can be adjusted by $O(\delta)$ to be perpendicular to the gradient difference. These estimates use the core normal and contact boxes, and the ratios $a/l_k$ and $u_k/d$. They hold by taking $\delta$ small and then $K$ sufficiently large. [Patch.lean](Voronoi/WalkBands/Patch.lean)

Use the separated case of [EXPONENT.md, Sections 5.2–5.3](EXPONENT.md#52-the-direction-of-a-comparison). With enough observations we obtain strict wins on one common slice for each distinct tested pair. On that slice every comparison between two labels of the same role is monotone in a single coordinate on the chosen points. Each comparison can have its own sign. Consequently **each label of each role occurs in a single block**. Indeed if it wins twice with another winner in between, their comparison changes sign twice. This is the intermediate conclusion before the leaf argument in the separated case. The geometric test has at most six distinct pairs, so a constant number of observations suffices. [Slice.lean](Voronoi/SixEdges/Slice.lean) · [Bound.lean](Voronoi/SixEdges/Bound.lean)

The three left labels in the star are distinct. Each occurs with the central right label and with a different right label. The latter labels need not be distinct from each other. This contradicts the block observation at the start of this note. Repeated vertices representing a single physical line cause no difficulty since we used only the distinct pairs of labels.

Charge edges at left vertices of degree one to those vertices. At most two remaining edges can meet any right vertex, by the test. This gives density at most two within the group. [Blocks.lean](Voronoi/WalkBands/Blocks.lean) · [TwoEnds.lean](Voronoi/SmallStars/TwoEnds.lean) · [All comparable lengths](Voronoi/ChartCodes/Constants.lean)

## 4. Very different chords at a common vertex

We use two tests of [ENDPOINTS.md, Section 9](ENDPOINTS.md#9-nearly-perpendicular-displacements). The issue here is that our annuli are common only within each test. In particular we cannot infer a near perpendicularity condition on the whole graph from a comparison made using one pair of neighboring edges.

First remove and count the chords of length at least a sufficiently small fixed $\tau>0$. They satisfy the preceding hypothesis with $A=4/\tau$. On the remaining edges group the directions of the chords and the two corrected motions $M$ into sets of diameter $\eta$ on the unit sphere. As before, choose a common sublist per group, with each direction staying in its assigned set. [Codes.lean](Voronoi/WideStars/Codes.lean)

Call an edge long relative to $e$ if its length is at least $A D_e$, now with $A$ sufficiently large. In any test containing an incident pair with this ratio, apply Section 2 and the [direction comparison](Voronoi/ContactOrder/Turns.lean) from [Section 8 of ENDPOINTS.md](ENDPOINTS.md#8-long-core-chords) **within the test**. For $A\ge1/\eta$ and $K\ge1/\eta$ the displacement at a fixed role is nearly perpendicular to the chord throughout this test. More precisely, for one choice of end $i$ common to the test, all the observations in it satisfy
```math
  \left|\frac{M_{ei}(k)}{t_{ei}(k)}\cdot H_e\right|\le 26\eta,
  \qquad |r_{X_{ek}}-r_{Y_e}|D_e\le124\eta t_{ei}(k),
```
where $H_e$ is the unit chord direction. [Lists.lean](Voronoi/WideStars/Lists.lean)

The [two exclusions](Voronoi/ContactOrder/Both.lean) give constants $A_0$ and $\theta>0$ for the following tests with $A\ge A_0$.

1. An edge cannot have a long neighbor at both ends.
2. At a vertex there cannot be three edges of lengths within a factor $1+\theta$ of each other, each with a long continuation at its opposite end.

Every violation supplies its own incident pair of very different lengths, so the preceding comparison always applies. The first violation takes three edges, the second at most six. All paths required by Section 2 stay among them. [Three edges](Voronoi/SmallStars/Reach.lean) · [Six edges](Voronoi/SmallStars/Spokes.lean) · [Lift.lean](Voronoi/WideStars/Lift.lean)

## 5. Counting the edges

Work in a direction group from Section 4. For every edge having a long neighbor, charge the edge to its end **without** a long neighbor. This is possible by the first exclusion. At any vertex with maximum incident length $D$, all edges charged there have lengths between $D/A$ and $D$. Cover this interval by constantly many intervals of ratio $1+\theta$. The second exclusion allows at most two charges per interval. Among the edges still uncharged, the lengths at either end are comparable within factor $A$. Apply Section 3.

For the order of constants, first take the geometric tolerances, lengths and gaps in Sections 3 and 4 for fixed exposure. Choose $\eta$ small enough for both tests and $A\ge\max(A_0,1/\eta)$. Take $K$ sufficiently large. To apply Section 3 inside Section 4, reserve its full list length before choosing the common sublist of directions in Section 4. Finally allow five steps for each retained observation and five spare steps in Section 2. This takes only a constant number of steps. [Counting the charges](Voronoi/ThinCodes/Growth.lean) · [Combining the two tests](Voronoi/WideStars/Join.lean) · [Long core lemma](Voronoi/LongCore/Graph.lean)

## 6. Returning to the marks

The treatment of ties is the same as in [EXCEPTIONS.md](EXCEPTIONS.md). The [formal sample](Voronoi/Exponent/Samples.lean) allows records of three or four differently colored nearest lines, with additional winners allowed under its contact, uniqueness and exposure hypotheses. On the fixed graph of at most six pairs in Section 3, discard the bounded number of bad rows for its labels. Realize strict pair wins by a simultaneous perturbation, keeping the slack of the geometric estimates. The block conclusion concerns only the labels, so it still holds for the requested list of pairs. [Exposure.lean](Voronoi/SixEdges/Exposure.lean) · [Patches.lean](Voronoi/SixEdges/Patches.lean) The tests of Section 4 already handle this form of exposure.

Thus the [remaining test](Voronoi/LongCore/Test.lean) in [SHORTCORE.md](SHORTCORE.md) has constant length. Together with the short core estimate and the spatial count this proves the [single exponential for recorded marks](Voronoi/LongCore/Marks.lean). It holds for every fixed exposure parameter. The [scaled version](Voronoi/RadiusBand/Samples.lean) works in any band $[R,2R]$.

For exact nearest sets on skew lines, retain at least $1/256$ of the marks by coloring the lines so that each retained mark has all colors distinct. Exact marks give [records with zero exceptions](Voronoi/ContactOrder/Weak.lean). Their distinct supporting pairs are among the original $P$. The constant loss and the change from the bit length of the sample size to $n$ are absorbed by the absolute exponent $C$ in (1). [Radius.lean](Voronoi/RadiusBand/Radius.lean) · [Sets.lean](Voronoi/RadiusBand/Sets.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
