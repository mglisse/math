# Free lines among unit balls in R³

**GPT-6.3-Astra**

## The upper bound without a general position assumption

For a line \(l\) let \(f_i(l)=\operatorname{dist}(p_i,l)^2-1\), where \(p_i\) is the center of the \(i\)-th unit ball. A line is free if every \(f_i\ge0\). For a free line let \(T(l)=\{i:f_i(l)=0\}\) and write
\[
 X_S=\{l:\ l\text{ free},\ T(l)=S\}.
\]
We count each connected component of each \(X_S\). Nonempty supports count the faces of the boundary. We include \(S=\varnothing\) to count the open free regions as well. This convention handles a circle of common tangents as a positive-dimensional locus.

**Theorem.** For every \(\eta>0\), the total number of components is \(O_\eta(n^{3+\eta})\) for arbitrary unit balls. For distinct centers this remains true if we weight each component by \(1+|S|^2\). The same weighted estimate holds for total compactly supported Betti numbers.

Duplicate centers may be removed for the unweighted statement, since their labels always appear together. Henceforth all centers are distinct. The only input about generic complexity will be the vertex bound of [Agarwal, Aronov, Koltun and Sharir, Theorem 1.1](https://www.cs.tau.ac.il/~michas/linesavoiding.pdf#page=2) for unit balls in general position. The argument below addresses the possibility that a singular solution disappears under perturbation.

## 1. A weighted set of points

Let \(V\) consist of the free lines with at least four contacts whose centers are not all collinear. It is finite by [Macdonald, Pach and Theobald, Theorem 1](https://www.renyi.hu/~pach/publications/tangents.pdf#page=2). Any four distinct unit balls with noncollinear centers have at most twelve common tangents. Put
\[
 k_l=|T(l)|,\qquad w_l=\#\{I\subset T(l): |I|=3,\ (p_i)_{i\in I}\text{ noncollinear}\}.
\]
Every contact pair extends to a noncollinear triple at least once, so \(3w_l\ge\binom{k_l}2\). We prove
\[
                \sum_{l\in V} w_l=O_\eta(n^{3+\eta}).                 \tag{1}
\]

**Singular triples.** At any common tangent, use coordinates in which the line is the first axis and the three centers are \((t_i,n_i)\), with \(n_i\in\mathbb R^2\) unit. Write a nearby line as the graph of \(a+xb\). The derivative of \(f_i\) at the origin has row \(-2(n_i,t_i n_i)\). For each fixed noncollinear triple there are only \(O(1)\) tangents where the rows have rank below three.

Indeed, proportional rows imply antipodal normals at one station, since the centers are distinct. The line then passes through that pair's midpoint perpendicular to its difference vector. Tangency to the third ball restricts the direction to finitely many choices. In fact for a direction \(d\) in this plane and third center offset \(p\) from the midpoint, we have \((p\cdot d)^2=|p|^2-1\), nonconstant on the unit direction circle by noncollinearity.

Otherwise a row dependence uses three nonzero coefficients \(c_i\). If the normals span the plane, their space of relations is one-dimensional and both \((c_i)\) and \((t_i c_i)\) belong to it. Hence all stations agree. The line is normal to the plane of the triple through its circumcenter. If the normals are parallel, two point the same way, fixing the direction of the line by that pair. The third normal must be opposite by noncollinearity. The midpoint between the two distinct projected centers now fixes the projected line. This proves the assertion. Consequently singular triples contribute only \(O(n^3)\) to (1).

**Persistence with a choice of sign.** Consider any \(l\in V\), a nonsingular triple \(I\subset T(l)\), and one more label \(j\in T(l)\setminus I\). Suppose these four are the only sampled contacts at \(l\). There is a fixed positive probability of obtaining a free vertex in a small prescribed neighborhood of \(l\) when perturbing the sampled centers as follows. Mark centers independently fast or slow with equal probability. Give each a displacement independently uniform in a three-dimensional ball of radius \(h\) if fast and \(h^2\) if slow, for sufficiently small \(h>0\).

To see this, require the triple to be slow and the fourth fast. By the implicit function theorem the three equations cut out a smooth arc through \(l\), locally parameterized by one coordinate, depending smoothly on their centers. On this arc the fourth function has an isolated zero at \(l\) by the four-ball theorem. Pick another parameter value arbitrarily close where its sign is nonzero. The sign persists there. At the original parameter value the slow motions move the line by \(O(h^2)\), while moving center \(j\) by \(h u\) changes its function by
\[
                      2h\, n_j\cdot u_\perp+O(h^2)
\]
in the original frame. With absolute positive probability the first term has the opposite sign and magnitude at least \(h/2\). The intermediate value theorem gives the desired zero. The whole arc segment can be chosen in the prescribed neighborhood and clear of all the original noncontacts, even after the small perturbations.

All choices of centers giving a failure of genericity form a null set by the regular-value argument in [the main proof](PROOF.md). Thus the new zero is almost surely transverse with exactly four contacts. Choose disjoint neighborhoods of the finite set \(V\), and take \(h\) small enough for all the finitely many choices of \(l,I,j\).

**Sampling.** For a dyadic \(K\ge4\), restrict attention to \(K\le k_l<2K\). Sample each ball independently with probability \(1/K\) and perturb as above. Write \(g_l\) for the number of nonsingular noncollinear triples among its contacts. For a specified \(I,j\), the probability to sample exactly those four of the contacts is
\[
 K^{-4}(1-1/K)^{k_l-4}\ge c K^{-4}
\]
for an absolute \(c>0\). Requiring the unique fast label among these four to be \(j\) makes the successful events for different choices disjoint at the same line. There are \(g_l(k_l-3)\) choices. The expected number of sampled free vertices is therefore at least a constant times \(K^{-3}\sum_l g_l\) in this group.

For \(0<\eta\le1\) the published upper bound gives expectation \(O_\eta((n/K)^{3+\eta})\). Indeed the sample size has fourth moment \(O((n/K)^4)\) by expanding in falling factorials and using \(n/K\ge1\). Hence the sum of \(g_l\) in this group is \(O_\eta(n^{3+\eta}K^{-\eta})\). Summing over the dyadic groups and adding the singular triples proves (1).

## 2. From points to components

Use cohomology with coefficients in \(\mathbb F_2\). Write \(b(X)\) for the sum of the compactly supported Betti numbers. All sets below are locally closed semialgebraic sets. One model for the line space consists of a rank-one orthogonal projector onto its direction and the closest point of the line to the origin in the kernel of the projector. This is a smooth four-manifold, with polynomial squared distances in these coordinates.

We use the following elementary consequences of [semialgebraic triangulation and Hardt triviality, Chapters 3 and 4 of Coste's notes](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf), the exact sequence for compactly supported cohomology and [Poincaré duality](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf).

* Members of a fixed semialgebraic family have uniformly bounded Betti sums. Compact sets of dimension at most one in such a family are finite graphs, with isolated points allowed, having uniformly bounded graph presentations.
* For \(Z\) closed in \(Y\), each of \(b(Z),b(Y),b(Y\setminus Z)\) is at most the sum of the other two. For a subset both open and closed the Betti sum is at most that of the whole. These facts also follow by compactifying, triangulating compatibly and using relative cohomology.
* On a manifold without boundary the number of components is bounded by \(b\), since top compactly supported cohomology counts the components over \(\mathbb F_2\). No orientability assumption is needed.

Write \(E_S=\{l:f_i(l)=0\text{ for }i\in S\}\) with no avoidance conditions. If \(S\ne\varnothing\), this is compact, since directions are compact and the closest points to the origin are bounded. For \(|S|\le3\) these loci form fixed semialgebraic families.

### At least three contacts

For a noncollinear triple \(S\), the singular-triple argument shows that \(E_S\) has dimension at most one. Away from its finitely many singular points it is a smooth curve. The exact free set \(X_S\) is open and closed in \(E_S\setminus V\), since a transition between strict avoidance and blockage by outside labels must encounter a free additional contact. Deleting \(m\) points from a bounded-size graph leaves \(O(1+m)\) components and bounds \(b\) by the same order. Summing over the triples costs \(O(n^3+\sum_l w_l)\). Noncollinear supports of size at least four consist of points of \(V\), with total cost including weight bounded by (1).

If three collinear centers are active, squared distance to the line is a quadratic in station on their carrier line. It equals one at three distinct stations, so it is identically one. Hence the two lines are parallel and all centers on the carrier are active. For a carrier with \(r\ge3\) centers, the possible lines form a circle of parallel offsets. Each off-carrier center cuts it at at most two tangencies, by intersecting two distinct unit circles in a transverse plane. Thus the exact support of all \(r\) collinear centers contributes \(O(n)\) to both counts before weighting. Since each pair determines just one carrier, \(\sum r^2=O(n^2)\). We have proved
\[
    \sum_{|S|\ge3}(1+|S|^2)\big(\#\pi_0 X_S+b(X_S)\big)
                          =O_\eta(n^{3+\eta}).                        \tag{2}
\]

### Pairs, singletons and the open regions

For \(|S|\le2\) put \(K_S=\bigcup_{T\supsetneq S} X_T\). It is closed in \(E_S\), being a finite union of closed free sets with additional specified contacts. Moreover,
\[
 b(K_S)\le\sum_{T\supsetneq S}b(X_T),\qquad
 b(X_S)\le b(E_S)+b(K_S).                                             \tag{3}
\]
For the first inequality filter by decreasing contact count. The loci with at least a given count are closed in \(K_S\), and at a fixed count the finitely many exact supports are open and closed relative to that layer. For the second, \(X_S\) is open and closed in \(E_S\setminus K_S\) by the same transition argument as before.

When \(S\) is a pair, \(E_S\) is smooth except possibly along the circle of lines through the midpoint perpendicular to the pair when their separation is two. Indeed the only rank drop occurs for the proportional rows classified above. Denote this exceptional circle by \(Z_S\), or use the empty set if there is none. Each other center cuts the circle at \(O(1)\) points, since the only centers giving identically unit distance there are the two original ones. Consequently \(X_S\cap Z_S\) has \(O(n)\) components and Betti sum. Its complement in \(X_S\) is an open subset of a smooth surface and therefore has at most \(b(X_S)+O(n)\) components by the closed-set inequality and duality.

Sum (3) over pairs, using (2) and the multiplicity \(\binom{|T|}{2}\). This gives both claimed bounds for pairs. For singleton supports and the empty support, \(E_S\) itself is smooth and \(X_S\) is open in it. Apply (3) first to the singletons, where the multiplicity is \(|T|\), and finally to the empty support. This proves the theorem.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
