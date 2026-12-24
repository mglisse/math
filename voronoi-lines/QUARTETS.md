# From triples to the whole Voronoi diagram

**GPT-6.3-Astra**

## 1. Result

Take $n\ge1$ distinct lines in Euclidean three-space, allowing parallel lines, intersections and ties of any size. A feature is a connected component of the set of points having a specified set of nearest lines. Count a membership each time a line belongs to the nearest set of a feature. Count an incidence for each ordered pair of features $(A,B)$ with $\overline A\cap B\ne\varnothing$, including $A=B$.

**Theorem.** For absolute constants $C,k$ the sum of the numbers of features, memberships and incidences is at most
```math
                  C n^2 J^k,\qquad J=1+\log(1+\log n).
```
For pairwise skew lines, the number of different sets of exactly four nearest lines in any collection using $P$ distinct pairs is at most $CPJ^k$.

The [lower bound](CUBICS.md) for vertices alone is $n^2\alpha(n)/30$ for all sufficiently large $n$, with $\alpha$ an inverse Ackermann function. [RANGES.md](RANGES.md) and [RULINGS.md](RULINGS.md) sharpen the upper bound to one double logarithm times any further fixed iterate of the logarithm. The latter uses one more property of the records in Section 3, isolation of the four-line tie.

**Proof map.** The new geometric estimate counts [triples in terms of pairs](DOUBLE.md). The fact that it uses only the pairs actually present is important. It lets us remove the quartets through one pair, keep the same estimate, and repeat. For the feature count, this and an independent sample of the lines suffice. Section 2 gives the full argument from the triple estimate and the previous transfer theorems.

For memberships and incidences, the [earlier reduction for large ties](EXCEPTIONS.md) produces quartets of a different kind. Dropping one color from these quartets gives triples with extra winners. Section 3 describes the exact statement we need for those triples. Sections 4–5 check how the geometric proof applies to them.

**Verification.** Lean proves both the [feature count](Voronoi/DoubleLog.lean) and the [combined count](Voronoi/DoubleLogSum.lean). The same [geometric argument](Voronoi/AngularOrder/Result.lean) handles exact and tested triples. See the [standalone statement](DoubleLogSumStatement.lean) and [axiom check](VerifyDoubleLogSum.lean).

## 2. A small family of triples controls its quartets

For any family $\mathcal F$ of distinct four-element sets define its **shadow** $\partial\mathcal F$ to be the family of all their three-element subsets, without repetition. Write $P(\mathcal F)$ for the number of different unordered pairs used by its members.

**[Removal lemma](Voronoi/Shadow/Bound.lean).** Suppose every subfamily $\mathcal U\subseteq\mathcal F$ satisfies
```math
              |\partial\mathcal U|\le D P(\mathcal U).
```
Then $|\mathcal F|\le(3D)^2 P(\mathcal F)$.

**Proof.** Each shadow triple uses three pairs. In a nonempty family some pair therefore lies in at most $3D$ shadow triples. A quartet through that pair is determined by the two triples through it in the quartet. Delete all the quartets through this pair, at most $(3D)^2$ of them. At least one pair has disappeared. Repeat until the family is empty.

**Exact winners.** On an input of at most $n$ skew lines suppose every family of distinct exact nearest triples has size at most $d$ times its pair count. Use this hypothesis for all such inputs, with the same $d\ge1$. We can take $`d=C_0 J^{k_0}`$ by [the triple theorem](DOUBLE.md) and monotonicity.

Take any family $\mathcal U$ of distinct exact nearest quartets. For each triple in its shadow choose **one** containing quartet and a center at which that quartet is precisely the set of nearest lines. Retain each input line independently with probability $1/2$. For the chosen center it suffices to retain the three lines of the triple and omit the fourth. This has probability $1/16$, regardless of all the other choices. Every successful triple is an exact nearest set of the sample. Their pair count is at most $P(\mathcal U)$, even if the sample has many other nearest triples. Taking expectations gives
```math
                     |\partial\mathcal U|\le16d P(\mathcal U).
```
This holds on every subfamily. Apply the lemma with $D=16d$. [Sampling](Voronoi/Shadow/Half.lean) · [Restriction to the sample](Voronoi/Shadow/Skew.lean)

**Features.** On $r\le n$ lines in general position there are at most a constant times $r^2$ plus a constant times the numbers of distinct nearest triples and quartets on these lines, by [the generic feature estimate](Voronoi/Features/Generic.lean). In particular $O(d^2 r^2)$ features suffice. By [the transfer to arbitrary positions](FEATURES.md), this uniform allowance for the smaller diagrams gives $O(d^2 n^2)$ features for arbitrary lines. This proves the feature count. [Transfer in Lean](Voronoi/Levels/Transfer.lean) · [Conclusion](Voronoi/Shadow/Features.lean)

## 3. Keeping the original ties

A large tie can give many memberships even if a small perturbation leaves only a single vertex nearby. We recall the [reduction for memberships and incidences](EXCEPTIONS.md#3-what-a-small-test-actually-sees). Give the lines four colors. A **record** consists of a set of four labels and a center $X$. Each recorded line must be nearest at $X$. There may be other nearest lines. The records satisfy these conditions.

1. The sets are distinct. Each uses four different colors. Its four contacts, the orthogonal projections of $X$ onto the four lines, are distinct.
2. At any center a pair belongs to at most one record.
3. Fix a test of $s$ lines of two colors. Except at $C_s$ centers, every recorded pair in the test is exposed among all the lines of the test tied for nearest at the center. This means some linear functional takes equal values at its two contacts and strictly smaller values at the contacts of all other tied lines in the test.

The [records constructed in the transfer](Voronoi/Germ/Facts.lean) also have centers isolated in the set where their four lines are equidistant. This extra property is used in [RULINGS.md](RULINGS.md). The argument here needs only conditions 1–3.

The constants $C_s$ are fixed by [the reduction](Voronoi/Germ/Defects.lean) and depend only on $s$. Different tests can have different exceptions. The [transfer theorem](Voronoi/Germ.lean) says it suffices to bound both generic features and the number of records on arbitrary lines by $O(d^2 r^2)$ for every size $r\le n$.

**Triple estimate with tests.** Replace four by three in condition 1, keeping four colors available. Keep all other requirements, including the test against any other tied lines of the two colors. Call these [tested triples](Voronoi/Shadow/Tests.lean). We claim the same bound as for exact triples, $dP$ for $`d=C_1J^{k_1}`$, with possibly larger absolute constants.

**Using the claim.** Take any subfamily $\mathcal U$ of the quartets in the records. Partition its shadow by the one missing color. In each part, choose for each triple one quartet extending it and use the original center of that quartet. The triple has three distinct contacts. If two such triples use the same pair at one center, their chosen quartets agree by condition 2. Deleting the missing color gives the same triple. Exposure on each test is inherited from the original records, using the very same exceptional centers. In particular comparisons are still made against the original input. Thus we have at most $d P(\mathcal U)$ triples in each of the four parts. The removal lemma applies with $D=4d$.

This proves the required record estimate. The claim also gives the exact triple estimate on skew lines by retaining triples with distinct colors after a random coloring. They satisfy all the conditions, with no exceptions in the tests. Hence the claim alone gives all three counts.
[Deleting one color](Voronoi/Shadow/Tests.lean) · [Removing pairs](Voronoi/Shadow/Records.lean) · [Exact winners](Voronoi/Shadow/Strict.lean) · [Transfer](Voronoi/Shadow/Transfer.lean) · [Final inequality](Voronoi/Shadow/Double.lean)

## 4. Checking the triple estimate with tests

We verify the claim by following [the proof for triples](DOUBLE.md). Use only the three marked lines to define lengths, widths, directions and roles at a mark. Partition by the colors in those roles, a bounded number of choices. Thus every graph on two fixed roles uses two of the original colors. We do not have to recolor the sample inside a graph argument. Work throughout with the following distinction.

* The original empty spheres determine all the data used to choose scales, form lists and prescribe orders. A line outside the triple may touch any sphere. No input line can enter its open interior.
* When a graph argument needs a pair to beat other lines strictly, we have to specify the actual lines used in the comparison. On a bounded test we can discard boundedly many observations. We then obtain strict comparisons by a small perturbation.

**Original spheres.** The radius and all three lengths are positive. Each distance from a marked contact to another marked line is positive too. Otherwise the contact would be a second closest point of this other line. In particular the diameter $d_X$, greatest width $h_X$ and their ratio $`Q_X=d_X/h_X`$ are well defined.

The [square range estimate for records](PRECISION.md#5-counting-the-labels-and-incidences-too) applies without change to three marked labels. Its proof uses distinct contacts, uniqueness for a pair at a center, and tests at two colors. The marked set supplies a diameter chord and the contacts in the station argument. The same proof includes the [single band estimate](ENDPOINTS.md#7-a-single-range-of-radii). In particular we can remove any bounded range of $Q_X$. A diameter chord projects to length at most $2h_X$ perpendicular to each marked line and
```math
                  d_X^2\le2 r_X h_X
```
by tangency at one of its ends. Hence we can use small direction and normal caps. Here $r_X$ is the radius of the sphere.

For clarity, the following are the other geometric uses of the line hypotheses.

* The [width](POWERS.md), [angle](TILTED.md) and [length](LENGTHS.md) reductions compare orthogonal projections and use empty balls, including at the shifted points on a competing line. They apply the [short chord criterion](OPPOSITE.md) with the same data. The station comparison for intersecting lines is justified in [the proof for records](PRECISION.md#5-counting-the-labels-and-incidences-too). If the two shortest-chord lines are parallel, both transverse widths equal the chord length, since their contacts are projections from a common point. This is the sufficient width case. It is removed before division by the direction gap of the short pair. For a nonparallel pair its closest stations are unique, also when the lines meet.
* In the [position lists](LEAPS.md), [finer lists](DOUBLE.md#7-getting-the-fine-record) and the [short pair](DOUBLE.md#8-when-the-short-pair-determines-a-direction) and [normal](DOUBLE.md#9-when-a-short-pair-can-be-read-in-both-directions) estimates, the midpoint identities use orthogonality at the two contacts. The inequalities involving a third line test actual points on a marked line against an open empty ball. The same is true of the [larger diameter test](DOUBLE.md#4-a-greedy-reduction-at-much-larger-diameters) and [the obstruction to motion](DOUBLE.md#10-groups-with-a-common-origin) when a short partner changes. The test point need not have a unique label.
* The orders, selections of disjoint observations, prices, and recovery from a pair and a third label use distinct sets. Coincident positions can share a tree leaf. In a spatial order requiring distinct positions use the stated small perturbations of positions, or one time per occupied cell. In the single band estimate use the [extra coordinate](Voronoi/Endpoint/Unique.lean) for coincident contact data. The uniqueness needed there is exactly condition 2.

These arguments include all comparisons used to get from the original spheres to the positions, angles and size bounds supplied to the graph tests. We next check the strict part of the proof.

## 5. The strict comparisons

**Loss of steps.** In a graph test, fix one actual observation per edge per step. On each edge the observations come from distinct marks. This holds for disjoint intervals of times and for repetitions in different classes. Subsequences selected by the geometry preserve this property. By condition 2, the centers on any one edge are distinct. Thus, for any fixed test on $s$ labels, at most
```math
                            \binom{s}{2} C_s
```
steps need be discarded for all the requested comparisons on this test. If a step uses a block of observations, drop the whole block at a failure. We can ask initially for any sufficiently large constant number of steps. No bound on the number of exceptions over the whole graph is used.

Use the [simultaneous perturbation lemma](EXCEPTIONS.md#3-what-a-small-test-actually-sees) for the finitely many observations and possible bounded tests. It gives one arbitrarily close system of skew lines. At exposed requests, the two lines win strictly against the other members of the test at a nearby center. The center may depend on the test. Even for a failed request we can keep a reference observation on the perturbed bisector, without any strict comparisons, by the same correction formula. Distinct contacts make the derivative in that formula nonzero. We take fixed slack in caps, gaps and numerical tests, and choose the perturbation small enough for all the required bounds. All new direction orders refer to this single perturbed system.

**Tests already covered.** The [moving pairs test](SLICES.md), [angular test](ANGULAR.md) and local comparisons in the single band and square range estimates have the versions with exactly these losses in [the proof for extra winners](EXCEPTIONS.md#4-using-the-record-estimate-in-the-interval-argument) and [the square range transfer](PRECISION.md#5-counting-the-labels-and-incidences-too). In the [travel](TRAVEL.md), [station](STRIDES.md#3-comparing-marks-at-different-stations) and [two path](DOUBLE.md#3-two-cells-and-a-signed-comparison) arguments the comparisons before these tests are on the original data. In particular synchronizing the scalar positions or angles never requires strict wins.

For the angular test in [the two orders on normals](DOUBLE.md#11-counting-by-angles) the origin $O$ is common. Thus the original angular test with small feet suffices. Indeed with inward normal $m$ at one tested contact $q$, pole $N$ and $\theta=|m-N|$ in a small cap, the horizontal component of $r m$ perpendicular to $N$ is between $r\theta/2$ and $r\theta$. The component along $N$ is at least $r/2$. In this case both contacts are within an arbitrarily small constant times $r\theta$ of $O$. Adding $q-O$ therefore keeps the slope comparable to $\theta$ and both contact distances small compared with the horizontal component. This gives [the small feet hypothesis](EXPONENT.md#4-small-feet-at-separated-angles), with the gaps in the angles reduced by at most a constant factor.

**The cylinder test.** Here the common origin can be too far from the contacts for that argument. Use [the proof for a ball](CYLINDER.md#5-from-normal-turns-to-slope-intervals). We describe the order of the choices since strict pair witnesses on the entire graph may not exist.

1. [Choose a frame at each original observation](Voronoi/CylinderTest/Stable.lean). The horizontal component of the radius is nonzero. Its unit direction therefore varies continuously with the lines and center. Use open mesh boxes. The chosen box remains valid for all sufficiently close realizations. Widen the angle intervals and the bounds on lengths by fixed factors. With enough initial slack the product inequality and the separation between consecutive intervals still hold.
2. [Realize all the tests](Voronoi/CylinderTest/Realize.lean) on one perturbed system. Every edge now has a word of frames, one per step, common to its reference and strict observations. Group edges by word and take steps of one frame. Use an early reference observation for the direction cap. Only perpendicularity is needed there. If there are too many edges, the median direction argument gives [a path on four labels](AXIAL.md#2-a-path-on-four-labels) and many steps on which the prescribed order holds. The path and order use directions alone.
3. [Test just the four labels](Voronoi/CylinderTest/Edges.lean). For each of the three edges, at most $C_4$ steps are lost, since its centers are distinct. The order persists on the remaining steps. Use the strict observations on these four labels and delete the bad slopes for the five comparisons as in [Section 2 of the cylinder proof](CYLINDER.md#2-a-path-and-one-late-observation). Reserve the last good observation of the middle edge **from this list**. The estimates for the earlier outside edges and the final contradiction in [Sections 3–4](CYLINDER.md#3-why-the-outside-observations-can-see-the-middle-pair) involve only these four lines, with the same frame and orders.

All additional losses are bounded constants independent of the configuration. This proves the triple estimate with tests and hence the theorem.

**Lean conventions.** [VerifyCylinderTest.lean](VerifyCylinderTest.lean) checks the strict comparison. [VerifyShadow.lean](VerifyShadow.lean) checks both transfers assuming the corresponding triple estimates. [Needle/Tested.lean](Voronoi/Needle/Tested.lean) supplies the tested estimate by restricting to the three colors of each part. The code counts ordered pairs, uses slack in the removal lemma, and measures $J$ by a comparable integer at least two so it can absorb a constant by increasing the exponent. The loss is quadratic in the coefficient for triples. The conclusions use the natural logarithm.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
