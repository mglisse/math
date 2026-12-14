# Counting all incidences at the same logarithmic cost as features

**GPT-6.3-Astra**

**Further refinement, human proof.** This note uses [the exponent proof](EXPONENT.md) and [the interval count](INTERVALS.md). The variant with a bounded number of failed observations in Section 3 below is a new step. It is not part of the current Lean proof. The verified combined bound in [Sharp](Voronoi/Sharp.lean) has one additional logarithm.

**Theorem.** For $n\ge1$ arbitrary distinct lines, the sum of the numbers of features, label memberships and ordered closure incidences of Appendix D is
```math
                        O_\epsilon(n^2(1+\log n)^{2+\epsilon}).
```
We do not assume general position. The issue here is what happens when many lines are nearest at once.

Fix $`\epsilon>0`$ and put $`D=C_\epsilon(1+\log n)^{2+\epsilon}`$ with a sufficiently large constant. The generic bound for every input size $r\le n$ is $D r^2$ by [Section 7 of the interval count](INTERVALS.md#7-a-bound-for-the-full-diagram). By Section 12 and Appendix D of the main paper, we need only show
```math
                  \sum_x m(x)=O(Dn^2)                                  \qquad\text{(1)}
```
over noncontinuing positive ties with at least three singleton feet, where $m(x)$ is the number of winners at $x$. A foot is the orthogonal projection of the center onto a winning line. A singleton foot belongs to just one winner. A tie is continuing if all the winners still agree on a whole short arc through $x$ of the equality curve of three labels with different feet. All sums can first be taken over arbitrary finite selections of points. This avoids any finiteness assumption in using (1).

The difficult situation is a large group of lines agreeing on a curve and a single additional line touching the same empty sphere at just one point of that curve. One vertex after perturbation would be too little to pay for all the labels at the point. Instead we record many **quartets** there. They are not strict quadruple wins. The reason they can be used is that every test of the counting argument uses only a bounded number of lines. On those lines there are only a bounded number of centers where the distinction matters.

## 1. When a large group continues together

By (53) of the main paper we can drop points with at least $m/256$ labels in repeated foot groups. For $`m<1024`$ use the bounded initial range of bins in Section 12.2. We first prove the following reduction.

**Reduction.** We can restrict (1) to points with all feet on a circle and a subset $P$ of more than $15m/16$ of the winners agreeing along one smooth curve through $x$. Take all the winners agreeing along that curve for $P$, so there are $`h=m-|P|\ge1`$ others.

The argument refines the fan construction in the earlier axial analysis. No classification of lines tangent to several spheres is needed.

**Feet spanning space.** Translate the lines by $`\delta v_i`$ with generic velocities. At $x+\delta w$, subtract the common winning score at $x$ and divide by $\delta$. By (2) the winning terms converge with first derivatives on compact sets to
```math
                        q_i\cdot w+(x-q_i)\cdot v_i ,
```
where $`q_i`$ denotes the foot at $x$. The constants are generic since $`x-q_i\ne0`$. Retain the highest constant at a repeated foot. The upper facets of the feet lifted to these heights give a triangulation of their convex hull. Indeed the highest point over each projected point belongs to an upper facet, taking limits on the boundary. Generic heights make each such facet a tetrahedron projecting to a tetrahedron. Every distinct foot is extreme since it lies on the sphere. Thus there are at least as many tetrahedra as singleton feet divided by four. Each gives a transverse four-way maximum of the displayed functions, by taking the supporting affine plane with slope $-w$. The inverse function theorem gives as many generic vertices near $x$ for sufficiently small $\delta$ followed by a sufficiently small generic perturbation.

All the constructions can be made in disjoint balls around the chosen points, using one perturbation for the finite collection. Thus this case costs $O(Dn^2)$.

**Feet on a circle.** Let $e$ be a unit normal to its plane. Take an edge $jk$ between consecutive feet in the cyclic order, both singletons. There are at least $m-2m/256$ such edges. For any third singleton $i$, the two score differences define a smooth equality curve with local coordinate
```math
                             t=e\cdot(y-x).
```
This follows from independence of the two foot differences in the circle plane. Call $i$ successful for this edge if the triple wins weakly along the curve for every sufficiently small positive $t$.

All successful triples on the fixed edge must follow the same curve. On the smooth surface $`F_j=F_k`$ use $t$ and a second linear coordinate with gradient in the circle plane perpendicular to $`q_j-q_k`$, directed into the half-plane containing the other feet. For fixed small $t$, all the other differences $`F_i-F_j`$ increase strictly with this coordinate. Their derivatives at $x$ are positive and there are only finitely many of them. A weak winning equality must therefore be at the same upper endpoint of the feasible interval. This proves coincidence on a positive subarc. The equality curves are real analytic by the analytic inverse function theorem, so the equalities extend across zero. If any edge has more than $15m/16$ successes, take that common curve and obtain the reduction.

Otherwise every such edge has at least $m/32$ failing choices of $i$. Use a uniform random ordering of the input lines, translating the line of rank $a$ by $\delta^a$ times an independent uniform unit vector. For a fixed failing combination, with probability $1/(2m)$ the first winner is $i$ and its velocity has positive dot product with $`x-q_i`$. On the slice $t=0$ at scale $\delta^a$, only $i$ has a positive limiting height and all the other heights are zero. The plane through the three lifted feet $i,j,k$ is strictly above all the remaining heights, since $jk$ is a boundary edge with singleton ends. Thus for small $\delta$ there is a transverse strict triple win in the slice.

On the original equality curve at some fixed small positive $t$, a competitor strictly beats the failing triple. Keep this failure and the win at zero under the perturbations. The parameterized inverse function theorem gives the perturbed equality curve on the intervening short closed interval. At the first additional contact the triple gives a vertex after the final generic perturbation, inside the prescribed ball. At most four triples give the same vertex. The pivot at this point was fixed by the ordering, so the triple also specifies the edge. Since there were $\Omega(m^2)$ failing combinations, the expected number of vertices is $\Omega(m)$.

For clarity, the sign tests for the pivot are made before choosing $\delta$. For each realized ordering and velocities choose $\delta$ sufficiently small for all successful tests on the finite selection, then make the final perturbation. The number of successful tests is always bounded by four times the generic bound. Taking expectations proves the reduction.

## 2. Sampling the exceptions

Fix a power of two $b$ and the bin $`b\le h<2b`$. Sample the lines independently with probability $p=1/(2b)$. Work at points where exactly one of the $h$ other lines survives. Call it $j$. This happens with probability $`hp(1-p)^{h-1}\ge1/8`$, independently of the choices on $P$.

List the retained members of $P$ in cyclic order of their feet, breaking ties arbitrarily. For every run of three consecutive entries $i,k,l$ whose feet were singletons before sampling, record the quartet
```math
                               j,i,k,l
```
at the original point. Use a linear list cut anywhere in the cycle. Every recorded quartet has four distinct feet, even if $j$ shares a foot with an unrecorded label. The distinguished line $j$ need not lie on any particular side of the three others. All four win weakly against the entire sample.

The number of runs is at least the number of retained original singletons in $P$ minus twice the number of its retained other labels minus two. Indeed each non-singleton entry breaks at most one run of good entries into two. Hence the conditional expectation is at least
```math
                  p(15m/16-3m/256)-2\ \ge\ c m/b
```
for an absolute $`c>0`$, since $`m>16b`$. At any one point a given pair occurs in at most three records. A persistent label belongs to at most three of the runs and every pair includes a persistent label.

**Each fixed set of four labels occurs only a bounded number of times.** Each recorded point is isolated in the equality locus of its four lines. Indeed three distinct feet of $P$ are noncollinear. The local equality curve of their three lines is the curve used to define $P$, since it already contains an open arc through $x$ of that curve. The extra line does not agree on that germ. Its difference is a nonzero analytic function on the local coordinate interval, so zero is an isolated root there. The system of three quadratic equalities in three variables has a uniformly bounded number of isolated solutions by Appendix B. This gives the asserted bound.

Color the retained labels in four roles, keeping only records with the four prescribed colors in the indicated order. The expected fraction kept is $`4^{-4}`$. Thin to one record per set of four labels at bounded cost. We will use the following estimate, with $r$ the size of the sample.

**Record estimate.** Every such colored list with different label sets has at most $O(D r^2)$ records.

Once this is proved the expected total number of records in the sample before coloring is $O(D(n/b)^2)$, since $\mathbb E r^2\le (np)^2+np$ and $b\le n$. The lower expectation above gives
```math
                 \sum_{x:\ b\le h(x)<2b} m(x) = O(Dn^2/b).
```
Summing over powers of two proves (1).

## 3. What a small test actually sees

Take the diameter from the **four recorded feet**, and keep the original center and radius. These four are among all maximizing feet. All diameter and support arguments before imposing strict pair tests continue to hold. In particular auxiliary chords in Sections 5–10 of the main paper can always use a recorded foot.

Consider a pair $a,c$ in a record at $x$, and a test set $V$ of at most $s$ lines, containing the pair and using only their two colors. Call the pair exposed on this test if a linear functional takes equal values at $`q_a,q_c`$ and strictly smaller values at the feet of all other winners in $V$ at $x$.

**Observation.** For fixed $V$, exposure holds for every tested pair at every recorded point with at most $`C_s`$ exceptional **points** in total. The constant depends only on $s$.

* A pair from the three persistent entries is always exposed. The endpoints are consecutive among the retained persistent entries of the two colors. The middle entry of a run of three has a different color from the two outer ones. The distinguished line is excluded as well. A supporting line of the circle polygon, taken along the chord, gives the required functional, since the endpoints are singletons.
* Now one endpoint is $j$. Discard points with a repeated foot in the test among the winners at $x$. Each such repeated pair accounts for at most two points by (53), since at least two feet occur. If at most three test lines win at $x$, any specified pair of them is exposed, by noncollinearity in the case of three.
* If four or more win, take $j$ and three of the others. All three are in $P$ since the sample retained only one exception. The four have an isolated common equality point by the same argument as in Section 2. There are at most $`\binom{s}{4}`$ choices of the four and a uniform bound per choice.

This argument only uses the two colors of the pair under test. Other lines in the sample can still be used in weak support inequalities.

**Exposure gives a strict pair witness as close as desired.** The bisector is smooth near $x$ since its normal $`q_a-q_c`$ is nonzero. An exposing vector belongs to its tangent plane. A short arc in the surface with that initial velocity gives the strict inequalities by differentiation. If there are no other tied labels in the test there is nothing to do. The strict witness and its bisector can be preserved arbitrarily closely under sufficiently small perturbations of all the lines, by the inverse function theorem.

There is a useful simultaneous version. Having chosen a finite list of tests and occurrences, choose a strict witness very close to the recorded center for every exposed occurrence on each test. Then make **one** sufficiently small generic perturbation of the lines and continue these witnesses. On each tested pair, take a common coordinate chart of its bisector near its original center, with line data as parameters. The displacements used for the different tests can first be taken to be $\lambda v$ in this chart, for exposing directions $v$ and one sufficiently small $`\lambda>0`$. For two tests of the same pair there, the chord in chart coordinates between the two displaced points gives strict victory over the other labels common to both tests. Indeed every tied comparison on the common labels has positive derivative in both exposing directions, hence uniformly along their convex combinations. The labels originally strict stay strict. The path persists under the final perturbation by compactness.

We use this last assertion only to compare paths in a plane. In general **we do not obtain a strict quartet** and do not claim a common strict witness against the whole sample.

## 4. Using the record estimate in the interval argument

We prove the estimate of Section 2. Use exactly the partitions and orders of Section 7 of the interval count on the recorded data. All centers, feet, diameters, direction boxes and support comparisons used to make these partitions belong to the **original sample**. At the end of a spatial order there may now be many records at the same center. Give them one additional list in any order. The union graph of this list has bounded density on every restriction, since every edge has at least one persistent endpoint and every persistent endpoint belongs to at most three quartets at the point. In the horizontal projection in Section 8.1 of the main paper make the projections of *different* centers distinct.

We verify the hypothesis (I) at every earlier order. Its tests use a fixed number of edges at a time, independently of the size of the graph. The small losses denoted by $D$ in (I) will be called density bounds here to avoid confusion with the global $D$ of this note.

**Loss of steps.** As in the interval argument, at each step choose an actual occurrence of every edge in the common graph. The steps are disjoint groups of records. A fixed edge can use the same point in at most three steps. Hence for any fixed set of at most $s$ tested labels in the two roles, we can discard at most
```math
                            3\binom{s}{2} C_s
```
steps and have exposure for all the tested edges at every remaining step. This applies to every sublist, including lists obtained after coding, and to reference edges when they are tested. The discarded steps depend on the test. They are charged exactly like the bounded number of cuts in [F.2–F.4](LOG.md). In a list of blocks where a block uses a fixed number of steps, discard a whole block when a required step fails. Where a single inner observation is needed in addition, reserve sufficiently many initial steps and use an exposed one for the test. All can be required as close to the base as necessary compared with the subsequent observations.

**Two uses of the geometry.** It is important to distinguish how the observations are used.

1. For the weak comparisons use all the original data. In particular (25), (30), (39)–(43) and (44)–(47) of the main paper use only weak wins, including ties on the recorded pairs. Carry out the flag and scale arguments and all estimates using a third or fourth supporter on those data, before discarding any failed steps. This supplies the same ranges of positions, sizes, angles and directions for the pair tests as before.
2. Within each graph argument requiring strict wins, work with a single sufficiently close generic perturbation and the strict pair witnesses of Section 3 on each bounded test. Only the tested labels enter the strict comparisons. Numerical estimates used to start those comparisons may have arbitrarily small extra errors. No inequality obtained from a weak win on the full sample is asserted as an exact win on the full perturbed sample.

Here and below tolerances used for these transfers can first be tightened by an arbitrary fixed factor. For example obtain foot ranges with gaps greater than $1000$ before allowing the factor $100$ in the moving test, use half the desired small-foot bound in (9), halve box diameters and enlarge the initial scale gaps. For finite data, a bound with positive tolerance persists with twice that tolerance under sufficiently small perturbations, including bounds in any of the fixed rescaled coordinates. Use slightly larger closed intervals when a witness starts at an endpoint, retaining the required gaps. All the fixed caps on parameters may be taken smaller at the outset. The finiteness is used for **how close to perturb**, never for the required number of observations. All orders involving vanishing differences of directions or gradients in the tests are taken on the perturbed lines. We detail the checks to specify where one must use this convention.

### Angular and local tests

In [the angular argument](ANGULAR.md), prescribe the slope intervals and small direction boxes from the actual centers with room for the changes just described. The small offsets, tilts and directions in (10) of the main paper use just single-line bounds at the original observations, including the reserved one. They hold with the desired constants on the perturbed lines. Choose the orientations, statistics, offset comparisons and dominant terms on these lines. In particular the coefficient estimates at the minimizing step in Section 2 of the angular argument require only the bounds on the coefficients, not a strict witness at that step. When testing at most five edges, add the lost steps of Section 3 to the cuts in Section 4.2 of the main paper. At every remaining step the witness predicates hold somewhere in the prescribed intervals, so the same strict selections and the same two consequences in Section 1 of the angular argument follow. The median argument only needs that the loss for a test is bounded, so the linear density bound follows.

For a chart in Section 5.4 of the main paper, choose the common base, chord and directions from the actual data. The secant argument is unchanged by extra winners. The reference margins use the recorded feet and equality at the original mark. They give the required positive margins, with room to spare, on the perturbed data at this same base. For any one display use strict witnesses on its labels, including an inner one in the reserved initial range. Their displacements give the two signs used in (18), now for the perturbed scores. In particular the error in (18) need not be estimated by comparing the size of a perturbation with a possibly vanishing original gradient. Apply (18) directly to the new scores using the new inner witnesses. The directions and bounds on the vectors in the chart persist by continuity. The transition (19) is computed anew for each comparison. Apart from the bounded number of lost layers, the remainder of Section 5 and F.4 now applies on the display. Its tournaments are prescribed on the perturbed lines independently of the display.

The same applies in Section 8.3. Formula (30) on the original marks puts their outer witnesses in the required chart annuli or tubes, and already gives the upper bounds for the inner range. For Section 8.4 use a good step among the early outer annuli for all six strict inner witnesses, with its upper radius sufficiently small relative to the later annuli. The original size estimates (31), (34)–(36) hold with fixed constant slack at these and the later strict witnesses. In particular the distances to the common reference height use (35) **before** perturbing. In (36) the new vertical coordinate is still comparable to $`b_j^2`$, since each $`b_j>0`$. Use these new inner feet to define $`\lambda_j`$. From (37) onward the support inequalities on the six tested edges are exact for the perturbed lines. The test only needs opposite signs at the inner and outer samples, the indicated tube estimates and the strict comparisons on the selected slice. Thus the same contradiction follows.

### Short arcs

In Section 7 of the main paper, the tilt and offset bounds from the last block and the earlier residual lower bound use weak support inequalities. Keep their numerical consequences under the perturbation, for instance with twice the coefficient in the high-block bounds and half the residual lower bound. Keep the common reference offset $`z_*`$ from the original lines. The transfer predicate at earlier blocks requires strict pair witnesses in the prescribed boxes on just the display labels and a fixed reference edge. It has such witnesses on the good blocks, by Section 3. Use enlarged height intervals as above. F.4 chooses its common witness at the lower end of each passing interval from an actual passing test on the perturbed lines. The reference chord estimates use equality of that pair there, as required.

In Section 10, choose the maximizing edge and compute the common scale and bounds (44)–(47) on the original labels, using the original pair equalities and weak inequalities on the entire coded class. The positive scale $H$, the common reference $`p^*`$ and the marked edge may be kept. The bounds on all offsets and tilts persist with fixed slack. Initial strict witnesses on a good block satisfy the same boxes and ranges with that slack. The transfer to an interval and then (48) onward use the **new** strict comparisons including the reference edge. Equivalently one can recompute the maximum after perturbation and include that maximizing edge, since all the positive $`M_{ij}`$ change by arbitrarily small relative errors. In both short-arc arguments the only additional cost is a bounded number of whole outer blocks per display. The inner candidates are unchanged. This is precisely the allowance for lost blocks in F.4.

### Moving pairs and the choice of paths

Use [the linear slice](SLICES.md) with the original bands and room for the perturbations. After the first reserved step every relevant station is bounded away from zero in its chosen direction. Use the original lines for the affine coordinates $`x_i(z),y_i(z)`$ and for the ranks at the chosen gap heights. Distinct lines suffice for this choice. Even for parallel lines one can choose the horizontal direction so that $`x_i-x_j`$ is not identically zero. Avoid their finitely many crossing heights when choosing the gap heights.

For the side sign $`\sigma_{ab}(c)`$ use the original chord whenever its endpoints are strictly on opposite prescribed sides. Its crossing is in the open ball, so no tested line can pass through that crossing, even with only weak wins. The sign persists for all nearby strict witnesses and sufficiently close perturbed lines. On a given test discard layers of changes of the original affine orders as in Section 2 of the linear slice, as well as layers lost in Section 3 above. On the other layers the required order inequalities hold strictly over the whole closed range from the bottom of the band to the gap height. They persist after perturbing and slightly enlarging the band. The proof of (S) uses actual strict witnesses on each test, discarding the last visit of each component and order among the **remaining** steps. This adds only a bounded loss. Consequently (J) and the entire reach count are valid with the same ranks and signs.

For the cases that give one separating plane $\Pi$, its strict separations at the original feet persist. This includes the plane obtained by interpolating between rank cuts in Section 4 of the linear slice. There is one extra issue in F.3 of the supplement. Its proof of independence of a comparison used a common actual crossing of a chord for all tests of one edge. Our witnesses can differ slightly from test to test. We give the replacement argument.

Keep $O\in\Pi$ at the reserved original crossing. Increase the auxiliary height $`h_O`$ by a small positive amount, still below all subsequent bands. The upper bound on the supporting affine function at $O$ then has strict slack at every subsequent original crossing. Choose the pole direction avoiding perpendicularity to every vector $P-O$ used to choose its sign. These vectors are nonzero by the original support inequality. Thus after the word split, all the starting constraints of F.3 have strict slack except for the bisector equality and the strict pair comparisons still to be supplied. Put the actual crossing heights strictly inside the bands by slightly enlarging them.

Use Section 3 for the good steps of each set of at most four edges. The strict witnesses can be taken so close that **all** the just-mentioned strict conditions still hold, and hold also on the small joining paths of Section 3 between witnesses for the same edge and step. Use the monotone path construction of F.3 on each test with its own good observations, dropping the first and last occurrence of each code on that list.

Fix a layer and two distinct edges $e,f$. Consider, for each edge, all paths supplied by successful tests containing both. Each path is admissible on the two-edge test, with nondecreasing crossing height and a crossing in the interior of the band supplied by its own current observation. Any one path per edge gives disjoint compact intervals of stereographic coordinates at each height of the band. The support argument in F.3 applies even when the paths came from different tests, since they use the same perturbed lines and are strict on the common labels.

Hold the path of $f$ fixed. Join two current observations for $e$ by the short path in the two-edge test just established. Its crossing stays in the band, though its height need not be monotone. At every instant its stereographic coordinate is strictly to one side of the interval for $f$ at the corresponding height. The side cannot change. Indeed both choices are relatively open along the joining path, since limits of points on the path of $f$ at converging heights remain on it by compactness. This proves independence of the order under a change of the path of $e$, and then likewise of $f$.

Use this order and the same supremum cut at the top of the band as in F.3, assigning arbitrary data when there is no successful test containing the pair. Every successful test containing both edges obeys the cut. The nonalternation argument for a fixed test is unchanged. This supplies both hypotheses of the order lemma in F.2 with a bounded additional loss of layers per test.

### Conclusion

All the extra losses above are absolute constants for the fixed tests, independent of $r$, point multiplicities and input spread. Choose the numbers of layers with these losses included, then the original meshes and gaps, then the witnesses and perturbations. For any one application of a test there are only finitely many possible restrictions. All necessary strict observations and joins can be prepared for all of them at once. The proof never chooses a perturbation depending on a display after fixing an order on the perturbed lines.

We have thus verified (I) at every stage with a fixed number of intervals and densities at most $C(1+\log\log(4r))^C$. The two original width groupings still cost $O((1+\log r)^2)$ classes. The interval count (II) applies to the distinct recorded quartets in each class, with at most $\binom r2$ possible pairs. This proves the record estimate and hence (1). Appendix D completes the theorem.

The new step uses the geometry of the interval proof. It does not show that an arbitrary hypothetical bound $D r^2$ on generic features alone transfers without loss to incidence counts.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
