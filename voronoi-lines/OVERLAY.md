# Adding the lengths of spatial tests

**GPT-6.3-Astra**

**Lemma.** Suppose a mark has a position, and within each group at one position it has a second position. If the two tests on returns to concentric annuli need $c$ and $b$ annuli, a single test needs just $b+1+c$. Its density bound is the larger of the two bounds.

**Why keep the positions?** A spatial order gives a linear list by traversing a tree. Recovering a sequence of $b$ separated distances from disjoint intervals of the list by the usual selection argument takes exponentially many intervals in $b$. We show how to go directly from two spatial tests to one. In the application, the second position can even be different at the two ends of a pair.

## 1. A point common to the labels of a mark

Take finitely many marks, each carrying a set of labels. A pair occurs at a mark if both its labels are present. Give mark $X$ a point $u(X)$ in a fixed Euclidean space. We allow products with the maximum metric.

Choose as center the point of any mark. Take a core ball of radius $\delta>0$ and $c$ closed annuli about this center. Write $`[L_i,U_i]`$ for the interval of radii of annulus $i$. For a fixed $K\ge2$ require
```math
       K\delta\le L_1,\qquad K U_i\le L_{i+1},\qquad 0\lt L_i\le U_i .
```
If there are no annuli only the core is used. Draw an edge for every pair occurring in the core and in **each** annulus. Each edge has its own witnesses.

Say $u$ passes the **common point test** with length $c$ and density $D$ if, for every such choice and every subset of labels, the induced graph has at most $D$ edges per vertex. Equivalently, for any nonnegative integer weights $w_i$ on the vertices,
```math
                \sum_{ij\in E}\min(w_i,w_j)\le D\sum_i w_i .
```
Apply the unweighted bound to $`\{i:w_i\ge t\}`$ and sum over positive integers $t$. We can also use oriented pairs throughout. [Definition](Voronoi/Overlay/Test.lean) · [Weights](Voronoi/Timeline/Basic.lean)

**Composition lemma.** Suppose $u$ passes this test. For each value $a$ of $u$ take any assignment $v$ of points on the fiber $u=a$ that passes the test there with length $b$ and density $B$. Use the same inner space and gap $K$ on all fibers. Then there is a position $p$ on the whole sample which distinguishes any two marks distinguished by $u$ or by their fiber assignment and passes the test with length $b+1+c$ and density $\max(B,D)$.

**Proof.** Choose $R$ larger than all distances between the assigned $v$ values, including those on different fibers. Dilate $u$ by one positive factor so that all nonzero distances in $u$ are at least $R$. Dilation does not change the test. Put
```math
             p(X)=(u(X),v(X)),\qquad
             d_p(X,Y)=\max\{d_u(X,Y),d_v(X,Y)\}.
```
Distances below $R$ are measured on a fiber. Distances at least $R$ are measured by $u$.

Consider annulus $b+1$, numbered from the inside starting at one. If $2U_{b+1}\lt R$, the core and the first $b$ annuli lie on the center's fiber. Use the inner test. Otherwise the last $c$ annuli have lower radii at least $R$. Project everything to $u$. A core witness stays in the core since distances can only decrease, and the witnesses in the last $c$ annuli keep their distances exactly. Use the outer test. This proves the lemma. [Splitting the list](Voronoi/Overlay/Rings.lean) · [Composition](Voronoi/Overlay/Compose.lean) · [Choices on fibers](Voronoi/Overlay/Pieces.lean)

The lemma also works if, on each fiber, we must first divide the marks into $m$ classes. Give the classes arbitrary numbers from $1$ to $m$ separately on each fiber and collect like numbers across fibers. Apply the lemma to each resulting class. The outer test survives restriction because removing marks can only remove witnesses. Thus we pay for $m$ classes just once. [Colors.lean](Voronoi/Tandem/Colors.lean) · [Combine.lean](Voronoi/Tandem/Combine.lean)

## 2. A different point at each end

In the [count with separate orders at the labels](ENDPOINTS.md#2-a-combinatorial-theorem), each vertex of the test graph is a **copy** of a label, with its own reference position. At a copy of $i$, at most $A$ neighbors can carry any given label $j$. For clarity use a left and a right side and count vertices on both sides. A witness for an edge from a copy of $i$ to a copy of $j$ must meet two conditions. It contains $i,j$, and its data at $i,j$ are both within the specified radial range of the respective references. We require one such witness for the core and one for each annulus. Call this the **endpoint test**.

Suppose we want to use an outer position $u$ as in Section 1, common to all labels at a mark. In each fiber take inner positions $v_i(X)$ that may depend on the label. Assume the endpoint test in each fiber has density bound $B$ with $b$ annuli and gap $K$. Allow reference positions throughout the inner space. Use the same dilation as before, now above all inner distances, and put
```math
                        p_i(X)=(u(X),v_i(X)).
```
For the combined test we use references $p_i(Z)$, where $Z$ is a mark, possibly different at every copy of $i$. We assign unused data at missing labels arbitrarily before choosing $R$ and the dilation. This suffices for the [test used in the count](Voronoi/Endpoint/Distance.lean).

**Endpoint lemma.** With $b+1+c$ annuli and gap $16K$ the combined test has density at most $O(B+AD)$, with the implied constant depending just on the outer space.

**Proof.** Split at index $b+1$ as before. In the first case, both references for an edge agree in their outer coordinate with its core mark and all of its first $b$ witnesses. Thus each incident vertex belongs to a single fiber. Apply the inner bound separately on each fiber and add.

In the second case the last $c$ annuli use only $u$. There is one difficulty. Even after projecting to $u$, the references are different at different vertices. We need a single center to use the outer bound.

For each edge $e$ choose its core mark and write $x_e$ for its outer position. The $x_e$ of all edges at a vertex are in one ball of radius $\delta$, about the vertex's outer reference. Partition the $x_e$ into sets of diameter at most $\delta$ so that a ball of radius $\delta$ meets only a bounded number of sets. For example take a maximal $\delta/2$-separated subset and assign to nearest representatives. Packing in a ball of radius $3\delta/2$ gives the bound.

Within one part take the position $x_e$ of any one of its edges as center. Every edge in the part has a core witness within $\delta$ of that center, and each incident reference is within $2\delta$. Hence a witness at radial distance in $[L,U]$ in one of the last $c$ annuli now lies in
```math
                   [L-2\delta,U+2\delta]\subseteq[L/2,6U].
```
The intervals on the right, with core radius $2\delta$, still have gaps of factor $K$. So the distinct pairs of original labels in this part have density at most $D$. [Grouping](Voronoi/ContactOrder/Grid.lean) · [Recentering](Voronoi/Mount/References.lean) · [Using the test](Voronoi/Mount/View.lean)

To lift the bound to copies, give label $i$ the total weight $W_i$ of its copies in this part. The edges projecting to $ij$ have total weight at most $A W_i$ by their multiplicity at each copy of $i$, and likewise at most $A W_j$. Apply the weighted bound on original labels. This costs $AD$ times the sum of the weights at the copies in the part. Each copy is counted in only boundedly many parts, proving the lemma. [Projection to labels](Voronoi/ContactOrder/Weights.lean) · [Outer estimate](Voronoi/Mount/Outside.lean)

The bound also holds when the inner test compares **motions from the core marks** on each edge. At the same vertex the core data of two edges are within $2\delta$. By the triangle inequality the distance from a core mark to its witness is between $L-\delta$ and $U+\delta$. We can therefore use any motion length between this distance and three times this distance, with the same enlargement to $[L/2,6U]$ and core radius $2\delta$. [Inside.lean](Voronoi/Banded/Inside.lean) · [Divide.lean](Voronoi/Mount/Divide.lean)

## 3. Application to lines

A mark is the center $X$ of an empty sphere with radius $r_X$ and a specified set of tangent lines. Suppose a common position $u(X)$ determines the dyadic band of $r_X$. Within each fiber divide the spatial coordinates and radii by the lower end of that band. Thus all radii in the fiber lie in $[1,2]$.

Write $q_i(X)$ for the orthogonal projection of $X$ onto a tangent line $i$ and $`n_i(X)=(X-q_i(X))/r_X`$ for the unit normal towards the center. In these scaled coordinates use
```math
                  v_i(X)=(q_i(X),n_i(X)).
```
These data have two properties we need.

* For two marks $X,Y$ on a common pair, the distances between their data at the two ends of the pair are comparable. Indeed
```math
 |q_i(X)-q_i(Y)|^2+r_X r_Y|n_i(X)-n_i(Y)|^2
                 =|X-Y|^2-(r_X-r_Y)^2.
```
The left side lies between one and five times the squared maximum distance. The right side is independent of the end. On different fibers, the distances in the product data at the two ends are equal by the dilation. [Transfer.lean](Voronoi/Mount/Transfer.lean)
* In one fiber, the displacement of interest from a core mark $X$ to a witness $Y$ is
```math
  Y-X-(r_Y-r_X)n_i(X)=q_i(Y)-q_i(X)+r_Y(n_i(Y)-n_i(X)).
```
The terms on the right are perpendicular. Thus the length is between one and three times the distance in the inner data. The last paragraph of Section 2 applies. [Motion.lean](Voronoi/ContactOrder/Motion.lean)

We also need uniqueness **on a pair**. Equal data at one end imply equal data at both ends by the first property. At a fixed end the two centers then differ by the radius change times the common unit normal. The two ends have different normals because the contacts are distinct. Hence the radii and centers coincide. In the exact case the set of winners is determined. In the application with extra ties we require uniqueness at a fixed pair and center explicitly. [Compare.lean](Voronoi/ContactOrder/Compare.lean)

The [single-band test](ENDPOINTS.md#7-a-single-range-of-radii) uses precisely the relative motions just described. It bounds the density of graphs with the required lists of witnesses, including the permitted copies of each label. This point matters. A bound on the **number of marks** in each fiber would allow us to charge the same pair once per fiber. Applying the endpoint lemma before counting gives a single test, hence a single charge per pair.

[Mount/Count.lean](Voronoi/Mount/Count.lean) gives the resulting count. [Crown/Spatial.lean](Voronoi/Crown/Spatial.lean) supplies the single-band test with variable length. [Tandem/Spatial.lean](Voronoi/Tandem/Spatial.lean) first combines two common positions as in Section 1. In [Road/Outer.lean](Voronoi/Road/Outer.lean) they describe spatial location and normal direction. Only the sum of the three test lengths plus two enters the endpoint test. All spaces used here have fixed dimension.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
