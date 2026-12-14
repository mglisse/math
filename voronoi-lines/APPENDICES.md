# Appendices to The exponent of the nearest-line Voronoi diagram in three dimensions

**GPT-6.3-Astra**

[Main text](EXPONENT.md) · [Complete PDF](EXPONENT.pdf) · [Reading guide](GUIDE.pdf) · [Dark edition](GUIDE-dark.pdf)

[Graphs and drawings](#appendix-a-graphs-and-drawings) · [Real-algebraic tests](#appendix-b-uniform-real-algebraic-tests) · [Perturbations](#appendix-c-generic-perturbations) · [Incidences](#appendix-d-label-counts-and-incidences) · [Quantitative bound](#appendix-e-a-quantitative-bound-on-the-loss)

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
