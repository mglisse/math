# Counting all incidences at the same logarithmic cost as features

**GPT-6.3-Astra**

**Further refinement.** This note uses [the exponent proof](EXPONENT.md) and [the interval count](INTERVALS.md). The [Lean theorem](Voronoi/Exposure.lean) combines the [reduction to a continuing group](Voronoi/Fan.lean), [sampling](Voronoi/Germ.lean) and [geometric tests](Voronoi/Exposure/Geometry.lean). The final examples in [Verify.lean](Verify.lean) spell out all three counts.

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

The difficult situation is a large group of lines agreeing on a curve and a single additional line touching the same empty sphere at just one point of that curve. A perturbation might leave us with only one vertex to pay for all the labels at the point. Instead we record many **quartets** there. Each records four of the nearest lines, allowing additional ties.

Here is what makes that choice useful. The interval argument can work with two different kinds of evidence. **To choose the order**, we use the original empty balls. Additional ties do no harm. **To compare two edges in the order**, we need strict wins, but only on the few labels in that comparison. For each such test we show how to recover strict wins with only a bounded number of exceptions. Different tests may lose different observations.

Sections 1–3 explain how to obtain these records. The counting argument in Section 4 needs only the conditions in the paragraph “Where the reduction ends” and the perturbation lemma that follows it.

## 1. When a large group continues together

**Reduction.** In (1) we may restrict to $m\ge1024$, fewer than $m/256$ labels in repeated foot groups, and a set $P$ of more than $15m/16$ of the winners continuing together on one smooth curve through $x$. The cost of the other points is $O(Dn^2)$ for any generic allowance $Dr^2$.

Here is a single argument for feet spanning space and feet in a plane. The key is to count the **endpoints of exposed edges** of the feet, using a moving third line as a pivot. We never need to triangulate the hull.

**Finding edges.** By (53) of the main proof the total number of labels in repeated foot groups is $O(n^2)$. By Section 12.2 the number of points under consideration is $O(Dn^2)$, summing the unweighted bounds over the bins. Thus we can pay for multiplicities below 1024 and for points with at least $m/256$ labels in repeated groups.

At each remaining point, for each singleton $j$ choose a nearest neighbor $k$ among the other winning feet. If the neighbor is a singleton too, there is a vector $v$ exposing precisely $j,k$, meaning that the functional $q\mapsto v\cdot q$ is maximized just at these two feet. Indeed take $`v=q_j+q_k-2x`$. The feet are on a sphere about $x$, so
```math
  2 v\cdot(q_i-q_j)=|q_j-q_k|^2-|q_j-q_i|^2-|q_k-q_i|^2.
```
This vanishes for $i=j,k$ and is negative for every other winner. If the neighbor is repeated, charge $j$ to that repeated foot. At any one foot the directions to singletons choosing it are at least 60 degrees apart, by the cosine rule. Compactness of the unit sphere bounds their number by an absolute constant. Thus over all the points the missed labels cost $O(n^2)$.

**Which pivots work?** Fix a chosen edge $jk$. For any other winner $i$ the three feet are distinct and noncollinear. The equalities of the scores $`F_j,F_k,F_i`$ define a smooth curve at $x$, by the inverse function theorem. Call $i$ a survivor if the triple wins weakly on a whole short arc through $x$, on **both** sides.

All survivors follow the same curve. To see this, choose a unit vector $e$ perpendicular to $`q_k-q_j`$ and $v$. On the bisector $`F_j=F_k`$, the slice of fixed height $t=e\cdot(y-x)$ has tangent $v$ at $x$ when $t=0$. Along it every other winning difference $`F_i-F_j`$ has strictly negative derivative in this direction. The coordinates on the bisector can therefore be taken to be $t$ and $v\cdot(y-x)$. In a small rectangle every such difference decreases strictly in the second coordinate. For any one $t$ there is at most one position where all these differences are nonpositive and at least one vanishes. Each survivor provides that position for every sufficiently small $t$. This proves the assertion.

If more than $15m/16$ labels survive on some edge, take the resulting curve and let $P$ be all the winners whose scores agree with $`F_j`$ on its germ at $x$. It contains those survivors and the two endpoints. Otherwise, each chosen edge has at least $m/32$ nonsurviving pivots.

**Realizing the pivot.** For a nonsurvivor $i$, choose a small parameter on its triple curve at which some other label strictly beats the triple. Now move just line $i$ by a sufficiently small translation with positive dot product against $`x-q_i`$. At $x$ its score increases, by (2). In the slice $t=0$, going a little in the direction of $v$ on the bisector of $j,k$ gives a strict pair win before the motion. Fix such a position. It stays a strict pair win for all sufficiently small translations. Between $x$ and this position the moving line must tie $j,k$, while every other line loses strictly. Thus we have a strict triple win.

The parameterized inverse function theorem keeps the triple curve defined over a short closed interval containing both the win and the chosen loss. Both strict observations persist under all sufficiently small further changes. Between them there must be a fourth contact. After a final generic perturbation this is a vertex. The construction takes place inside an arbitrarily small prescribed ball around $x$.

**One perturbation for all points.** Choose disjoint balls for the finite selection. Choose a uniform random ordering of the input lines and one common translation direction uniformly among the six signed coordinate vectors and zero. Process the lines in this order. A test at $x$ succeeds if the first winner processed is a nonsurviving pivot and the direction has positive dot product against its residual $`x-q_i`$. This has probability at least $1/(32\cdot7)$ per chosen endpoint $j$, since the residual is nonzero. Use a sufficiently small translation at each step. An earlier motion of a nonwinner leaves the scores of the winners unchanged and the nonwinner strictly below them near $x$. All earlier successes persist by the preceding paragraph. There are finitely many requirements at each step.

Each vertex of the final generic diagram pays for at most four successful endpoints. Its ball identifies $x$, and the endpoint label $j$ is one of its four winners. Taking expectations pays for all the chosen endpoints at cost $O(Dn^2)$. This proves the reduction.

**Lean.** [Nearest neighbors](Voronoi/Fan/Closest.lean) · [Packing](Voronoi/Fan/Pack.lean) · [Same curve](Voronoi/Fan/Survivors.lean) · [Pivot](Voronoi/Fan/Pivot.lean) · [Ordering](Voronoi/Fan/Order.lean) · [Counting](Voronoi/Fan/Failures.lean) · [Reduction theorem](Voronoi/Fan.lean)

## 2. Sampling the exceptions

Let $P$ be maximal on its germ and let $`h=m-|P|`$. At least one winner lies outside $P$, since the full tie is noncontinuing. The feet of $P$ lie on a circle. Indeed differentiating each score difference along the curve at $x$ shows that the feet have equal projection onto its tangent $e$.

**Cutting the circle.** Choose one singleton foot $`q_k`$ of $P$ before sampling. Use it as the cut in the cyclic order and omit $k$ from the list, even if retained. Equivalently, invert the circle about this foot. For $`i\in P\setminus\{k\}`$ put $`z_i=q_i-q_k`$. The points $`w_i=z_i/|z_i|^2`$ lie on a line, since
```math
           w_i\cdot e=0,\qquad w_i\cdot(x-q_k)=1/2.
```
Use either order along this line, breaking ties arbitrarily. This makes the supporting chords used below particularly simple. A chord between two entries puts all the entries outside their interval, including the cut point, on one side.

**Sampling.** Fix a power of two $b$ and work in the bin $`b\le h<2b`$. Retain lines independently with probability $p=7/w$, where $w=32b+7$. The constants leave room to throw away incomplete triples. With probability at least
```math
                   hp(1-(h-1)p)\ \ge\ 1/78
```
exactly one of the $h$ outside winners survives. This follows by fixing that winner and using the union bound on the others. Call it $j$. Conditional on this event the choices on $P$ are unchanged.

List the retained members of $`P\setminus\{k\}`$ in the order just defined. Take **disjoint blocks of three** starting at the beginning, dropping up to two entries at the end. Discard any block containing a foot that was repeated before sampling. For each remaining block record its three lines together with $j$ at the original point. The quartet has four distinct feet, even if $j$ shares a foot with an unrecorded label. All four win weakly against the entire sample. A specified pair occurs **at most once** at this point, since only $j$ can be used twice.

A retained label with a repeated foot costs at most one block. The conditional expected number of records is therefore at least
```math
         \frac{p(|P|-1-3m/256)-2}{3}\ \ge\ \frac{m}{3w},
```
using $`|P|>15m/16`$, $`m>16b`$ and $m\ge1024$. Unconditionally this gives at least $m/(234w)$ records in expectation.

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

* A pair from the three persistent entries is always exposed. The endpoints are consecutive among the retained persistent entries of the two colors. The middle entry of a block of three has a different color from the two outer ones. The distinguished line is excluded as well. A supporting line of the circle polygon, taken along the chord, gives the required functional, since the endpoints are singletons.
* Now one endpoint is $j$. Discard points with a repeated foot in the test among the winners at $x$. Each such repeated pair accounts for at most two points by (53), since at least two feet occur. If at most three test lines win at $x$, any specified pair of them is exposed, by noncollinearity in the case of three.
* If four or more win, take $j$ and three of the others. All three are in $P$ since the sample retained only one exception. The four have an isolated common equality point by the same argument as in Section 2. There are at most $`\binom{s}{4}`$ choices of the four and a uniform bound per choice.

This argument only uses the two colors of the pair under test. Other lines in the sample can still be used in weak support inequalities.

**Where the reduction ends.** From here on one can forget the origin of the records. We have distinct sets of four winners, one of each color, with four different feet. At each center each pair is used at most once. Exposure on each two-color test fails at only a bounded number of centers as above. These are precisely the hypotheses [Tested](Voronoi/Germ/Selection.lean). The remaining estimate is that any such family on $r\le n$ lines has $O(Dr^2)$ members.

**Lean.** [Analytic alternative](Voronoi/Germ/Analytic.lean) · [Maximal group](Voronoi/Germ/Maximal.lean) · [Circle order](Voronoi/Germ/Order.lean) · [Blocks](Voronoi/Germ/Record.lean) · [Expectation](Voronoi/Germ/Expected.lean) · [Summation](Voronoi/Germ/Billing.lean) · [Failed tests](Voronoi/Germ/Defects.lean) · [Conditional transfer](Voronoi/Germ.lean)

**Perturbation lemma.** Fix any finite list of occurrences and tests on which the recorded pair is exposed. With one arbitrarily small perturbation to pairwise skew lines, we can choose a strict pair witness arbitrarily close to each recorded center on each of its tests. For two tests of the same pair at the same occurrence we can also join their witnesses by a short path of strict pair wins on the labels **common to the two tests**.

Here is an explicit construction. For the pair $a,c$ at $x$ keep the original normal $`N=q_a(x)-q_c(x)\ne0`$ fixed. At a nearby point $z$, with possibly perturbed scores, write
```math
  (F_a-F_c)(z+uN)=C+Bu+Au^2,\qquad
  u=\frac{-2C}{B+\sqrt{B^2-4AC}}.
```
At the original data $C=0$ and $`B=|N|^2>0`$. Thus the formula corrects $z$ continuously onto the bisector near these data. It works even when $A=0$.

First keep the lines fixed and take $z=x+t v$, where $v$ exposes the pair on one test. Since $v$ is tangent, $C=O(t^2)$, so the correction is also $O(t^2)$. The score advantage over every other tied label in the test has positive derivative along $v$. The corrected point is therefore a strict witness for small $`t>0`$. For two tests, interpolate linearly between their exposing vectors. The estimate for the correction is uniform on the segment, and for each other tied label common to the tests the derivative has a positive minimum there. Originally strict comparisons stay strict. This gives the desired path at the same $t$. Now choose one sufficiently small $t$ for the finite list, then perturb all the lines together. By continuity and compactness all the corrected paths still work.

We use this last assertion only to compare paths in a plane. In general **we do not obtain a strict quartet** and do not claim a common strict witness against the whole sample.

[Correction onto the bisector](Voronoi/Exposure/Normal.lean) · [Tangency](Voronoi/Exposure/Tangent.lean) · [Strict margins](Voronoi/Exposure/Margin.lean) · [Joining paths](Voronoi/Exposure/Join.lean) · [Simultaneous choice](Voronoi/Exposure/Simultaneous.lean)

## 4. Using the record estimate in the interval argument

We prove the estimate of Section 2. Use exactly the partitions and orders of Section 7 of the interval count on the recorded data. All centers, feet, diameters, direction boxes and support comparisons used to make these partitions belong to the **original sample**. At the end of a spatial order there may now be many records at the same center. Give them one additional list in any order. No pair occurs twice in this list. Thus even two disjoint intervals of the list have no common edge. In the horizontal projection in Section 8.1 of the main paper make the projections of *different* centers distinct.

We verify the hypothesis (I) at every earlier order. Its tests use a fixed number of edges at a time, independently of the size of the graph. The small losses denoted by $D$ in (I) will be called density bounds here to avoid confusion with the global $D$ of this note.

**Loss of steps.** As in the interval argument, at each step choose an actual occurrence of every edge in the common graph. The steps are disjoint groups of records. A fixed edge can use the same point in only one step. Hence for any fixed set of at most $s$ tested labels in the two roles, we can discard at most
```math
                            \binom{s}{2} C_s
```
steps and have exposure for all the tested edges at every remaining step. This applies to every sublist, including lists obtained after coding, and to reference edges when they are tested. The discarded steps depend on the test. They are charged exactly like the bounded number of cuts in [F.2–F.4](LOG.md). In a list of blocks where a block uses a fixed number of steps, discard a whole block when a required step fails. When an inner observation is also needed, ask for one extra usable step and use the first usable one. For example, in the chart test take four times its upper radius as the new inner radius. This reduces the guaranteed gap to the later observations by at most a factor of four. The same choice works on rows already bracketed by the outer blocks of F.4.

**Two uses of the geometry.** It is important to distinguish how the observations are used.

1. For the weak comparisons use all the original data. In particular (25), (30), (39)–(43) and (44)–(47) of the main paper use only weak wins, including ties on the recorded pairs. Carry out the flag and scale arguments and all estimates using a third or fourth supporter on those data, before discarding any failed steps. This supplies the same ranges of positions, sizes, angles and directions for the pair tests as before.
2. Within each graph argument requiring strict wins, work with a single sufficiently close generic perturbation and the strict pair witnesses of Section 3 on each bounded test. Only the tested labels enter the strict comparisons. Numerical estimates used to start those comparisons may have arbitrarily small extra errors. No inequality obtained from a weak win on the full sample is asserted as an exact win on the full perturbed sample.

Here and below tolerances used for these transfers can first be tightened by an arbitrary fixed factor. For example obtain foot ranges with gaps greater than $1000$ before allowing the factor $100$ in the moving test, use half the desired small-foot bound in (9), halve box diameters and enlarge the initial scale gaps. For finite data, a bound with positive tolerance persists with twice that tolerance under sufficiently small perturbations, including bounds in any of the fixed rescaled coordinates. Use slightly larger closed intervals when a witness starts at an endpoint, retaining the required gaps. All the fixed caps on parameters may be taken smaller at the outset. The finiteness is used for **how close to perturb**, never for the required number of observations. All orders involving vanishing differences of directions or gradients in the tests are taken on the perturbed lines. We detail the checks to specify where one must use this convention.

[One center](Voronoi/Short/Terminal.lean) · [Exceptional steps](Voronoi/Exposure/Loss.lean) · [Rows for a display](Voronoi/Exposure/Rows.lean) · [Allowances](Voronoi/Exposure/Allowance.lean)

### Angular and local tests

In [the angular argument](ANGULAR.md), prescribe the slope intervals and small direction boxes from the actual centers with room for the changes just described. The small offsets, tilts and directions in (10) of the main paper use just single-line bounds at the original observations, including the reserved one. They hold with the desired constants on the perturbed lines. Choose the orientations, statistics, offset comparisons and dominant terms on these lines. In particular the coefficient estimates at the minimizing step in Section 2 of the angular argument require only the bounds on the coefficients, not a strict witness at that step. When testing at most five edges, add the lost steps of Section 3 to the cuts in Section 4.2 of the main paper. At every remaining step the witness predicates hold somewhere in the prescribed intervals, so the same strict selections and the same two consequences in Section 1 of the angular argument follow. The median argument only needs that the loss for a test is bounded, so the linear density bound follows.

For a chart in Section 5.4 of the main paper, choose the common base, chord and directions from the actual data. The secant argument is unchanged by extra winners. The reference margins use the recorded feet and equality at the original mark. They give the required positive margins, with room to spare, on the perturbed data at this same base. For any one display use strict witnesses on its labels, including an inner one in the reserved initial range. Their displacements give the two signs used in (18), now for the perturbed scores. In particular the error in (18) need not be estimated by comparing the size of a perturbation with a possibly vanishing original gradient. Apply (18) directly to the new scores using the new inner witnesses. The directions and bounds on the vectors in the chart persist by continuity. The transition (19) is computed anew for each comparison. Apart from the bounded number of lost layers, the remainder of Section 5 and F.4 now applies on the display. Its tournaments are prescribed on the perturbed lines independently of the display.

The same applies in Section 8.3. Formula (30) on the original marks puts their outer witnesses in the required chart annuli or tubes, and already gives the upper bounds for the inner range. For Section 8.4 use a good step among the early outer annuli for all six strict inner witnesses, with its upper radius sufficiently small relative to the later annuli. The original size estimates (31), (34)–(36) hold with fixed constant slack at these and the later strict witnesses. In particular the distances to the common reference height use (35) **before** perturbing. Keep the **original** feet $Q^j$ in (36) and their slopes $`\lambda_j`$. For example, at the new inner point the horizontal and vertical errors relative to $Q^j$ can be kept within $`O(\eta b_j)`$ and $`O(\eta b_j^2)`$ respectively. Use the original station estimate first and then continuity, since $`b_j>0`$. On the entire allowed box the same orders of error follow from the station formula for the new lines. From (37) onward the support inequalities on the six tested edges are exact for the perturbed lines. The test only needs opposite signs at the inner and outer samples, the indicated tube estimates and the strict comparisons on the selected slice. Thus the same contradiction follows.

[Angles](Voronoi/Exposure/Angles.lean) · [Charts](Voronoi/Exposure/ChartRule.lean) · [Comparable distances](Voronoi/Exposure/Comparable.lean) · [Unequal distances](Voronoi/Exposure/Disparate.lean)

### Short arcs

In Section 7 of the main paper, the tilt and offset bounds from the last block and the earlier residual lower bound use weak support inequalities. Keep their numerical consequences under the perturbation, for instance with twice the coefficient in the high-block bounds and half the residual lower bound. Use the same reference line to compute the common offset $`z_*`$ on the perturbed lines. Its change is arbitrarily small. The transfer predicate at earlier blocks requires strict pair witnesses in the prescribed boxes on just the display labels and a fixed reference edge. It has such witnesses on the good blocks, by Section 3. Use enlarged height intervals as above. F.4 chooses its common witness at the lower end of each passing interval from an actual passing test on the perturbed lines. The reference chord estimates use equality of that pair there, as required.

In Section 10, choose the maximizing edge and compute the common scale and bounds (44)–(47) on the original labels, using the original pair equalities and weak inequalities on the entire coded class. The positive scale $H$, the common reference $`p^*`$ and the marked edge may be kept. The bounds on all offsets and tilts persist with fixed slack. Initial strict witnesses on a good block satisfy the same boxes and ranges with that slack. The transfer to an interval and then (48) onward use the **new** strict comparisons including the reference edge. Equivalently one can recompute the maximum after perturbation and include that maximizing edge, since all the positive $`M_{ij}`$ change by arbitrarily small relative errors. In both short-arc arguments the only additional cost is a bounded number of whole outer blocks per display. The inner candidates are unchanged. This is precisely the allowance for lost blocks in F.4.

[Last block](Voronoi/Exposure/Outer.lean) · [Vertical estimates](Voronoi/Exposure/Vertical.lean) · [Parabolic bounds](Voronoi/Exposure/Parabolic.lean) · [Mixed case](Voronoi/Exposure/MixedBand.lean)

### Moving pairs and the choice of paths

Use [the linear slice](SLICES.md) with the original bands and room for the perturbations. After the first reserved step every relevant station is bounded away from zero in its chosen direction. Use the original lines for the affine coordinates $`x_i(z),y_i(z)`$ and for the ranks at the chosen gap heights. Distinct lines suffice for this choice. Choose the vertical direction from a fixed-size mesh adjusted slightly so that no line is horizontal. A pair of distinct lines can coincide at just one height at most. Avoid those finitely many heights in the gaps. A horizontal coordinate separating all the intersection points on each chosen plane now exists.

For the side sign $`\sigma_{ab}(c)`$ use the original chord whenever its endpoints are strictly on opposite prescribed sides. Its crossing is in the open ball, so no tested line can pass through that crossing, even with only weak wins. The sign persists for all nearby strict witnesses and sufficiently close perturbed lines. On a given test discard layers of changes of the original affine orders as in Section 2 of the linear slice, as well as layers lost in Section 3 above. On the other layers the required order inequalities hold strictly over the whole closed range from the bottom of the band to the gap height. They persist after perturbing and slightly enlarging the band. The proof of (S) uses actual strict witnesses on each test, discarding the last visit of each component and order among the **remaining** steps. This adds only a bounded loss. Consequently (J) and the entire reach count are valid with the same ranks and signs.

[Choices of view](Voronoi/Exposure/PassageView.lean) · [Strict side signs](Voronoi/Exposure/PassageSign.lean) · [Rank comparisons](Voronoi/Exposure/PassageChecks.lean) · [Interpolating a plane](Voronoi/Exposure/PassageThrough.lean)

For the cases that give one separating plane $\Pi$, its strict separations at the original feet persist. This includes the plane obtained by interpolating between rank cuts in Section 4 of the linear slice. There is one extra issue in F.3 of the supplement. Its proof of independence of a comparison used a common actual crossing of a chord for all tests of one edge. Our witnesses can differ slightly from test to test. We give the replacement argument.

First enlarge each band slightly, so all its crossing heights are interior. Put $`O_0\in\Pi`$ at the reserved original crossing and use the **upper endpoint of its band** for $`h_O`$. Every supporting affine function under consideration takes a value strictly less than $`h_O`$ at $`O_0`$. Indeed its values at the two feet of the reserved chord are at most their squared norms, both strictly below that endpoint. Take the same convex combination.

Fix a unit pole direction $N$ in the plane and slide the origin to $`O=O_0+\delta N`$. For all sufficiently small $`\delta>0`$ the finitely many strict bounds persist. A plane crossing $P$ stays where it is, so
```math
             (P-O)\cdot N=(P-O_0)\cdot N-\delta.
```
Avoid the finitely many forbidden values of $\delta$. All pole signs are now strict at once. After the word split in F.3 we have room to move each witness, retaining the chosen sign, the support inequality at $O$ and the height constraints.

Use Section 3 for the good steps of each set of at most four edges. The strict witnesses can be taken so close that **all** the just-mentioned strict conditions still hold, and hold also on the small joining paths of Section 3 between witnesses for the same edge and step. Use the monotone path construction of F.3 on each test with its own good observations, dropping the first and last occurrence of each code on that list.

Fix a layer and two distinct edges $e,f$. Consider, for each edge, all paths supplied by successful tests containing both. Each path is admissible on the two-edge test, with nondecreasing crossing height and a crossing in the interior of the band supplied by its own current observation. Any one path per edge gives disjoint compact intervals of stereographic coordinates at each height of the band. The support argument in F.3 applies even when the paths came from different tests, since they use the same perturbed lines and are strict on the common labels.

Hold the path of $f$ fixed. Join two current observations for $e$ by the short path in the two-edge test just established. Its crossing stays in the band, though its height need not be monotone. At every instant its stereographic coordinate is strictly to one side of the interval for $f$ at the corresponding height. The side cannot change. Indeed both choices are relatively open along the joining path, since limits of points on the path of $f$ at converging heights remain on it by compactness. This proves independence of the order under a change of the path of $e$, and then likewise of $f$.

Use this order and the same supremum cut at the top of the band as in F.3, assigning arbitrary data when there is no successful test containing the pair. Every successful test containing both edges obeys the cut. The nonalternation argument for a fixed test is unchanged. This supplies both hypotheses of the order lemma in F.2 with a bounded additional loss of layers per test.

[The shift](Voronoi/Exposure/PassageOrigin.lean) · [Choice of pole](Voronoi/Exposure/PassageReserve.lean) · [Paths at varying heights](Voronoi/Log/Connect.lean) · [Order on a layer](Voronoi/Exposure/PassageLayer.lean) · [Moving pairs](Voronoi/Exposure/Motion.lean)

### Conclusion

All the extra losses above are absolute constants for the fixed tests, independent of $r$, point multiplicities and input spread. Choose the numbers of layers with these losses included, then the original meshes and gaps, then the witnesses and perturbations. For any one application of a test there are only finitely many possible restrictions. All necessary strict observations and joins can be prepared for all of them at once. The proof never chooses a perturbation depending on a display after fixing an order on the perturbed lines.

We have thus verified (I) at every stage with a fixed number of intervals and densities at most $C(1+\log\log(4r))^C$. The two original width groupings still cost $O((1+\log r)^2)$ classes. The interval count (II) applies to the distinct recorded quartets in each class, with at most $\binom r2$ possible pairs. This proves the record estimate and hence (1). Appendix D completes the theorem. The [calculation with absolute constants](INTERVALS.md#8-a-bound-with-absolute-constants) applies to the sum because the number of exceptions in each geometric test was independent of the final exponent.

The [repetition theorem](REPETITIONS.md) sharpens the remaining combinatorial estimate for these same densities. The [single logarithm bound](ANCHORS.md) applies to both the exact and the recorded sets used here. The new step for incidences uses the geometry of the interval proof. It does not show that an arbitrary hypothetical bound $D r^2$ on generic features alone transfers without loss to incidence counts.

[Tests](Voronoi/Short/Geometry.lean) · [Counting argument](Voronoi/Short/All.lean) · [Quartet estimate](Voronoi/Exposure/Payment.lean) · [Final bound](Voronoi/Exposure.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
