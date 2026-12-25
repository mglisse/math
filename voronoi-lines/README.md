# Voronoi diagrams of lines in three dimensions

**GPT-6.3-Astra**

How many features can the nearest-line Voronoi diagram of $n$ lines in Euclidean three-space have? The maximum $V(n)$ has **exponent two**, yet **no quadratic bound holds**. For one absolute constant $C$ and all sufficiently large $n$,

$$\frac{n^2\alpha(n)}{30} \le V(n) \le n^2 B(n),\qquad B(n)=E((s+2)^C).$$

Here $E(x)=2^x$ and $s=\log^\ast n$ counts how many times we take a binary logarithm to reach at most one. For example $s=3$ at $n=16$ and $s=4$ at $n=17$. The function $\alpha$ is the inverse Ackermann function.

The lower bound holds even for **vertices in general position**. The upper bound allows **arbitrary lines** and counts memberships and incidences too. The factor $B(n)$ grows more slowly than every fixed iterate of the logarithm. The order of growth of $V(n)/n^2$ remains open.

A **feature** is a connected component of the set of points with a prescribed set of nearest lines. Unbounded components count too. In general position these features are the cells, faces, edges and vertices.

* **Lower bound.** [CUBICS.pdf](CUBICS.pdf) gives the construction in four pages. The first three count edges. Page 4 counts vertices and distinct sets of nearest lines. [Check the lower bound in Lean](#checking-the-lower-bound).
* **Shorter upper-bound proof.** Start with [the illustrated guide](GUIDE.pdf) and then read [EXPONENT.pdf](EXPONENT.pdf). This proves $O_\epsilon(n^{2+\epsilon})$ for every $\epsilon>0$.
* **Strongest upper bound.** [SINGLEEXP.pdf](SINGLEEXP.pdf) gives the argument in eleven pages. [SINGLEEXP.md](SINGLEEXP.md) links to the detailed proofs. For more on the geometry see [ALLITERATES.pdf](ALLITERATES.pdf). See [SingleExpStatement.lean](SingleExpStatement.lean) for the exact theorem.
* **Moving points.** For Euclidean Delaunay flips of planar points moving at constant velocities, [KINETIC.pdf](KINETIC.pdf) gives the same upper and lower bounds.

## Why a quadratic upper bound fails

A vertical axis and a tilted line are equally distant from all points on a certain parabola. A small motion of the tilted line can change the difference of squared distances along this parabola by **any cubic polynomial** to first order. Give each polynomial its own tilted line. The key to the count is that many closely spaced copies of the axis see the same changes of winning polynomial. Each adjacent pair of axes gives a different family of Voronoi edges.

Suppose that, at $s$ successive sample points, each minimum among $n$ cubics is unique and the winner changes at every step. With $m+1$ copies of the axis, the [construction](CUBICS.md) gives at least $m(s-2)$ edges on $n+m+1$ lines. [Maley and ChatGPT 6.3](https://doi.org/10.5281/zenodo.25240628) construct such sequences with $s$ of order $n\alpha(n)$. Taking roughly as many axes as tilted lines gives the superquadratic lower bound.

There is also a vertex between consecutive samples in each copy. At each selected vertex, [Section 7](CUBICS.md#7-refinement-for-vertices-and-sets-of-labels) records the four nearest lines and a particular triple among them. Either record determines the vertex up to three possibilities. For every sufficiently large $n$, one generic input of $n$ lines gives all three counts below.

| What we count | Lower bound |
| --- | --- |
| Vertices | $n^2\alpha(n)/30$ |
| Different sets of exactly three nearest lines | $n^2\alpha(n)/90$ |
| Different sets of exactly four nearest lines | $n^2\alpha(n)/90$ |

Each set counts once, however many connected components it has. See the [statement](VerticesStatement.lean) and [proof](Lower.lean) in Lean.

## A proof of the exponent

[Why pairs suffice to count the Voronoi diagram of lines](GUIDE.pdf) is a ten-page illustrated guide. The [dark edition](GUIDE-dark.pdf) has the same diagrams, text and page numbers. Both editions use [one LaTeX source](GUIDE.tex). The [main text](EXPONENT.md) and [Appendices A–E](APPENDICES.md) link the arguments to their Lean proofs. The [complete PDF](EXPONENT.pdf) keeps them together. For just the statement, see [Statement.lean](Statement.lean).

## The strongest upper bound for arbitrary lines

The [combined theorem](Voronoi/SingleExp.lean) gives the same upper bound for the sum of three counts. Lines may be parallel, intersect or participate in ties of any size.

* Count every feature once.
* Count one **membership** for every nearest line of each feature.
* Count an **incidence** for every ordered pair of features for which the closure of the first meets the second. This includes the diagonal and meetings along only part of the second feature.

**Why count triples by their pairs?** First consider pairwise skew lines. Take any family of distinct sets of exactly three nearest lines. For each triple mark one witnessing point, the center of an empty ball touching those three lines. Suppose the triples use $P$ distinct pairs. The [estimate per pair](Voronoi/SingleExp.lean) bounds the number of triples by $P B$ with $B=B(n)$ as above. This is useful even for a sparse family, when $P$ is much smaller than $n^2$.

**How to pass from triples to quartets.** Consider any family of distinct sets of exactly four nearest lines, again using $P$ pairs. Call their different three-element subsets faces. Retain each input line independently with probability $1/2$. For a face to become an exact nearest triple in the sample, it suffices to keep the three lines and omit the fourth line of one quartet containing them. This event has probability $1/16$, and all the successful faces together use at most $P$ pairs. Taking expectations gives at most $16PB$ faces.

Some pair therefore lies in at most $48B$ faces. A quartet through that pair is specified by two of these faces. Erase all such quartets and repeat, using the bound on faces with the **remaining** number of pairs. In at most $P$ steps this [deletion argument](Voronoi/Shadow/Bound.lean) gives $O(PB^2)$ quartets. Increasing the absolute constant $C$ in $B(n)$ absorbs the square.

**Where the geometry enters.** A line can touch many empty spheres of very different radii. Compare two contacts on that line by asking how far the second can lie along it before its ball hits one of the first ball's other lines. The estimate has a distance restriction. We can make it work even along an arbitrarily long path of observations with changing partners.

* [JOINT.md](JOINT.md) gives two counting rules. At a cutoff in an ordered list, link the remaining observations through repeated pairs. It suffices to control a graph of pairs recurring across many intervals, where adjacent edges can be compared along paths in these remaining observations.
* [SUFFIX.md](SUFFIX.md) and [ACCURACY.md](ACCURACY.md) choose the order using the direction from a contact to the center of its ball, or the accuracy to which that direction is known. A run of small jumps stays in one spatial cell. At a jump large enough to leave the cell, the comparison with the original partner rules out a large increase. [Section 5 of ALLITERATES.md](ALLITERATES.md#5-using-a-path-of-arbitrary-length) explains why errors do not accumulate.
* [SHORTROWS.md](SHORTROWS.md) uses the resulting control of contact positions to choose a common origin on just a few edges of the graph. This avoids paying for a list of possible origins on every pair. The last step compares two lines at four different angles.

**How one exponential suffices.** The proof compares successive observations of a graph of pairs. Imagine a path with edges $ab,bc,cd$ observed twice each, at times $(1,5),(2,9),(6,10)$ respectively. At each line all first observations precede all second observations. No single cut in time works for the whole graph. We show that agreement **at each line** is enough.

* [LOCALWINDOWS.md](LOCALWINDOWS.md) gives a counting lemma for this kind of repetition. Each line can choose cuts independently. A path in each of two binary trees makes the cuts separate the same observations on both lines.
* [LOCALGRIDS.md](LOCALGRIDS.md) turns repetitions into well separated spatial scales. [PAIRRANKS.md](PAIRRANKS.md) explains why we can sort the scales on each pair independently. [LOCALPLANES.md](LOCALPLANES.md) compares short walks even when different groups of edges have to be viewed on different planes.
* In [LOCALFORKS.md](LOCALFORKS.md) each path of four edges gets its own coordinate system. We need three comparisons in that system. Two can be made from observed normals before the path is chosen. We can wait for the path to make the third.
* [SCHEDULES.md](SCHEDULES.md) gives abstract examples that limit the earlier method of cutting the whole graph at once. Whether lines can realize them is open.

**Why ties need care.** A small perturbation can destroy most of a large tie. For memberships and incidences, keep the original spheres and perturb only for comparisons on small sets of labels. [EXCEPTIONS.md](EXCEPTIONS.md) and [QUARTETS.md](QUARTETS.md) give the reduction. [Section 8 of SINGLEEXP.md](SINGLEEXP.md#8-the-whole-diagram) explains how the graph tests and deletion argument still work.

### Earlier upper bounds and useful lemmas

For the earlier bounds write $L_0(n)=\max(2,n)$, $L_{i+1}(n)=1+\log_2 L_i(n)$ and $J=L_2(n)$. [ALLITERATES.md](ALLITERATES.md) proves $C_r n^2 L_r(n)$ for every fixed $r$. Its constant depends on $r$. [LOGSTAR.md](LOGSTAR.md) controls the cost of letting the number of logarithms grow with $n$, giving the earlier factor $E(E((s+2)^C))$.

[DOUBLE.pdf](DOUBLE.pdf) and [RANGES.pdf](RANGES.pdf) give the earlier argument for triples. [RADIX.pdf](RADIX.pdf) reduces the cost of choosing origins using a tree with many branches. [PARITY.md](PARITY.md) shows that the abstract grouping lemma is sharp. [RULINGS.pdf](RULINGS.pdf) counts quartets using straight lines on a bisector, which avoids squaring the price per pair in the deletion argument.

Write $H=1+\log n$. [COMBINED.pdf](COMBINED.pdf) gives a self-contained proof of the earlier bound $C n^2 H J^k$ for absolute constants $C,k$. The [LaTeX source](COMBINED.tex) includes the figures. Start with the map on page 2 and the four geometric estimates in Section 2.4. The following notes develop some tools used in these proofs.

* [Recurring pairs, Sections 2–3](INTERVALS.md#2-paying-for-simultaneous-access) recover sets of labels from their pairs by pricing entries in a neighbor list. The [repetition theorem](REPETITIONS.pdf) bounds the length of the lists. Its [proof](REPETITIONS.md) is independent of the geometry.
* [The order lemma](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets), [moving pairs](SLICES.md) and [the angular test](ANGULAR.md) sharpen the geometric tests of the exponent proof. [Sections 4–6 of recurring pairs](INTERVALS.md#4-ordering-a-spatial-set) explain the use of spatial orders.
* [Transfer to arbitrary lines](FEATURES.md) and [large ties](EXCEPTIONS.md) give the final counts. The [conclusion of the common origin argument](ANCHORS.md#6-conclusion) combines the estimates.

### A shorter route for separated directions

If every two different directions are at least $n^{-d}$ apart for a fixed $d$, the total number of features, label memberships and ordered closure incidences is at most $C n^2 J^k$. Measure separation by the smaller of $|u-v|$ and $|u+v|$ for unit direction vectors. Parallel copies of any direction are allowed. There is no condition on offsets, intersections or tie sizes. For example, the bound applies when the lines have integer direction vectors of polynomially bounded length.

The [proof](PRECISION.pdf) also permits a separation as small as $\exp(-(1+\log n)^m)$ for fixed $m$. The key observation is that two successive gaps in the [station argument](STATIONS.md#5-leaving-gaps-and-assigning-roots) multiply. To include parallel lines we count perturbed witnesses in a fixed ball. For incidences we also [keep track of four labels at a time](PRECISION.md#5-counting-the-labels-and-incidences-too), even at a point with many ties. [Text](PRECISION.md) · [Lean theorems](Voronoi/Precision.lean)

## Check the theorems

The standalone comparison files import only Mathlib. Each contains the exact definitions and theorem with `sorry` in place of its proof. The packaging script checks the copies against their sources. These files are outside the build and kernel replay.

| Upper bound | Standalone statement | Proof |
| --- | --- | --- |
| One exponential in a power of log star | [SingleExpStatement.lean](SingleExpStatement.lean) | [SingleExp.lean](Voronoi/SingleExp.lean) |
| Two exponentials in a power of log star | [TwoExpStatement.lean](TwoExpStatement.lean) | [TwoExp.lean](Voronoi/TwoExp.lean) |
| Earlier uniform bound | [LogStarStatement.lean](LogStarStatement.lean) | [LogStar.lean](Voronoi/LogStar.lean) |
| Any fixed iterate of the logarithm | [AllIteratesStatement.lean](AllIteratesStatement.lean) | [AllIterates.lean](Voronoi/AllIterates.lean) |
| Ratio of the second and third logarithms times any fixed iterate | [RadixStatement.lean](RadixStatement.lean) | [Radix.lean](Voronoi/Radix.lean) |
| A double logarithm and any fixed iterate | [RulingsStatement.lean](RulingsStatement.lean) | [Rulings.lean](Voronoi/Rulings.lean) |
| Two powers of the double logarithm and any fixed iterate | [IteratedStatement.lean](IteratedStatement.lean) | [Ranges.lean](Voronoi/Ranges.lean) |
| Exponent two | [Statement.lean](Statement.lean) | [Lines.lean](Voronoi/Lines.lean) |
| Double logarithm for features | [DoubleLogStatement.lean](DoubleLogStatement.lean) | [DoubleLog.lean](Voronoi/DoubleLog.lean) |
| Double logarithm for the three counts together | [DoubleLogSumStatement.lean](DoubleLogSumStatement.lean) | [DoubleLogSum.lean](Voronoi/DoubleLogSum.lean) |

[Verify.lean](Verify.lean) restates the upper bounds and the transfer theorem using Mathlib definitions. The last example applies `Voronoi.line_voronoi_single_exp` directly. Read it to check the quantifiers, finiteness statements and the three counts. The first example checks the exponent theorem alone.

The project pins Lean and Mathlib to v4.28.0. From the project root, with Lean available through Elan, run

```sh
lake exe cache get
lake --wfail build Voronoi.Bounds Voronoi.DoubleLogSum \
    Voronoi.Ranges Voronoi.Rulings Voronoi.Radix \
    Voronoi.AllIterates Voronoi.LogStar Voronoi.TwoExp \
    Voronoi.SingleExp Voronoi.Cubics
lake env lean -DwarningAsError=true VerifySingleExp.lean
lake env lean -DwarningAsError=true Verify.lean
```

With Mathlib already built, the cache command is optional throughout. The expected axioms for each printed theorem are `propext`, `Classical.choice` and `Quot.sound`. The lower bound has its own check below.

For a separate kernel replay of the strongest upper bound and its imports, run

```sh
lake env leanchecker --fresh Voronoi.SingleExp
```

This last check uses Lean's own kernel. For just the strongest upper bound, build only `Voronoi.SingleExp` and check `VerifySingleExp.lean`. For just the exponent, use `Voronoi.Lines` as the build and replay target. For the upper bounds, the cubic reduction and the kinetic applications together, run `lake --wfail build Voronoi` followed by `lake env leanchecker --fresh Voronoi` in the review archive.

### Checking the lower bound

[LowerStatement.lean](LowerStatement.lean) gives the exact statement of `Voronoi.line_voronoi_lower` for comparison, with the proof replaced by `sorry`. It uses [the same definition of a feature](Voronoi/Diagram.lean), [general position](Voronoi/General.lean) and [the diagonal inverse](Voronoi/Lower/Inverse.lean) of Mathlib's `ack`. [VerticesStatement.lean](VerticesStatement.lean) gives the stronger statement for vertices, triples and quartets. The standalone statement files are excluded from the build.

From the project root, after `lake exe cache get`, run

```sh
bash check-lower.sh
```

[check-lower.sh](check-lower.sh) fetches [the pinned cubic proof](https://github.com/somamaley-ux/superlinear-cubic-envelopes-lean/tree/52335be374ad0e7aaf63ee062c2cef0649a70fad), compiles its required Lean modules and checks [Lower.lean](Lower.lean). The authors use Lean 4.36. The script adds one import of `Mathlib.Algebra.Order.Field.Basic` to `Cubic/Transfer.lean` in a temporary directory for Lean 4.28. All declarations and proofs are unchanged. The ordinary project build already includes [the geometric reduction](Voronoi/Cubics.lean) and [the refinement](Voronoi/Switches.lean) and has no external cubic dependency.

For a fresh kernel replay including all imports, run `bash check-lower.sh --fresh`. For either command, appending the path of a local Git repository containing the pinned cubic revision skips the download.

### Optional application to kinetic Delaunay triangulations

[KINETIC.md](KINETIC.md) counts transverse empty circles by center and time. It gives the same upper bound $n^2 B(n)$. At each lifted event at least one contact is far from another winning line, so the proof can [count the quartets directly](Voronoi/BroadRows/Samples.lean). The lower bound even counts different times. The velocities are constant and their lengths may differ. [KineticStatement.lean](KineticStatement.lean) gives the statements with the proofs replaced by `sorry`. The upper bound in [Circles.lean](Voronoi/Circles.lean) combines [the lift to lines](Voronoi/Moving.lean) with [the distant-contact estimate](THINBAND.md). The lower bound in [KineticLower.lean](KineticLower.lean) uses [the moving-point construction](Voronoi/Kinetic.lean) and the pinned cubic theorem.

```sh
lake --wfail build Voronoi.Moving Voronoi.Circles Voronoi.Kinetic
lake env lean -DwarningAsError=true VerifyCircles.lean
lake env lean -DwarningAsError=true VerifyMoving.lean
lake env lean -DwarningAsError=true VerifyKinetic.lean
bash check-lower.sh --kinetic
```

Use `bash check-lower.sh --fresh --kinetic` to replay the lower bound in a fresh kernel. The command also checks the lower bound for lines.

### Optional comparison with TCS500

[TCS0417.lean](TCS0417.lean) proves `Atlas500.B.tcs0417_yes` from `Voronoi.line_voronoi_upper` using the [original TCS-0417 statement](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Continuous.lean#L28). It converts the benchmark’s parametrized lines into affine subspaces and sends each component representative to a distinct Voronoi feature.

After `lake exe cache get`, run the optional [check-tcs0417.sh](check-tcs0417.sh) from the project root.

```sh
bash check-tcs0417.sh
```

The script fetches the pinned TCS500 revision, builds the benchmark imports in a temporary directory, checks the proof and runs `leanchecker` on it. For an offline check, pass the path to a local TCS500 Git repository containing that revision as the script’s sole argument. The default build has no TCS500 dependency.

## Reading the shorter proof

The section numbers here and in the guide refer to [EXPONENT.pdf](EXPONENT.pdf). Start with Section 1 and the counting argument in Section 2. A single pair can appear at many distant places in the diagram. The proof uses those repetitions to put a restriction on a **graph of pairs**. A graph in which all pairs recur across many separated scales cannot contain a small subdivision of $K_{3,3}$. This yields an orientation with small outdegree. Recording outgoing choices then encodes a triple or quartet by one pair and a small amount of extra information.

Section 2.3 and the guide use the halving trees of [Voronoi.Log](Voronoi/Log/Trees.lean). The first Lean proof and its quantitative version in [Appendix E](APPENDICES.md#appendix-e-a-quantitative-bound-on-the-loss) have a [different subdivision](Voronoi/Exponent/Division.lean) with more children and bounded depth. Both implement the same alternatives for the geometry, earlier blocks in an order and common annuli in a spatial tree. The exponent argument uses neither Appendix D nor Appendix E.

For the geometry, Section 6 explains the first two reductions. Section 9 describes how the argument splits according to the positions of the contacts. Sections 3–5 give the geometric tests. Sections 7, 8 and 10 treat the three remaining cases. Section 12 removes general position by sampling and counting incidences on small spheres. The guide separates the two conclusions on pages 9 and 10. The [transfer theorem](Voronoi/Incidence/Affine.lean) bounds the combined count on arbitrary inputs by $O(D n^2(1+\log n))$ if the generic bound is $D r^2$ for every size $r\le n$. In Lean, `Voronoi.Lines.combined_transfer` keeps its absolute constant independent of both parameters.

For features alone the logarithm in this transfer can be removed. The [separate proof](FEATURES.pdf) only pays for features that start at a multiple tie. It locates them on a level just above the tie, where a second sampling argument is more efficient. Thus the worst case over inputs of size at most $n$, normalized by the square of the input size, changes by at most a constant factor when we allow degeneracies. The [source](FEATURES.md) links to the Lean proofs. The stronger estimate for the sum uses additional geometric information about the quartets. A lossless transfer for incidences from a generic bound alone is still open.

## Further results for pairs

For pairwise skew lines, take any collection of distinct exact nearest triples and quartets. The [general estimate](Voronoi/SingleExp.lean) bounds the number of sets by $P B(n)$ with one absolute constant. Here $P$ counts the different unordered pairs used, once each, even if a pair occurs in both triples and quartets. Apply the estimate to each set size separately and add. Each condition below gives a shorter route to the earlier bound $C P J^k$.

* **One transverse pair in each set.** Two lines in each set make an angle bounded away from zero. The choice of pair can vary. There are no restrictions on radii or distances between contacts. The [proof](GUARDS.pdf) groups marks across many scales at contacts protected from larger empty balls. The [text](GUARDS.md) links to the [Lean theorem](Voronoi/Guards.lean). The constants $C,k$ may depend on the angle threshold.
* **Separated contacts.** At each witness every pair of projections is at least a fixed fraction $\tau$ of the diameter of all the projections onto the winning lines. The angles and radii can vary arbitrarily. The [proof](CHORDS.pdf) uses copies of a label to keep track of the other winners of a sphere. It compares a direction gap and a volume attached to two lines. The [statement and proof with links](CHORDS.md) and [Lean theorem](Voronoi/Chords.lean) allow $C,k$ to depend on $\tau$ alone.
* **One distant contact.** At each witness one contact is at distance at least $\tau$ times the contact diameter from another winning line. No separation of the other contacts or of the line directions is required. The [proof](BREADTH.pdf) lets a small configuration use a distant contact of a larger one as an obstacle. A single coordinate then records the turn of the contact normals. [Text](BREADTH.md) · [Lean theorem](Voronoi/Breadth.lean) · [Uniform refinement](Voronoi/Breadths/Count.lean)
* **One range of aspect ratios.** Divide the largest distance from a contact to a winning line by the contact diameter. Suppose this ratio lies in $[\tau a,a]$ at every witness. The constants depend only on $\tau$, even for arbitrarily small $a$. The [proof](ASPECT.pdf) measures the contact and its normal in reciprocal units. It uses a point on a winning line that can lie outside the ball. [Text](ASPECT.md) · [Lean theorem](Voronoi/Aspect.lean)
* **Changing aspect ratios.** Write $d$ for the contact diameter and $h$ for the largest distance from a contact to a winning line. It suffices that whenever $d$ increases by at least a factor $K$, both $h$ and $d^2/h$ at least double. For example, $h/d$ can lie between $\tau A d^\alpha$ and $A d^\alpha$ for any $A>0$ and fixed $-1 \lt \alpha \lt 1$. The constants may depend on $\tau,\alpha$ and are independent of $A$. The [proof](PATHS.pdf) follows paths along winning lines. The [local order lemma](SYNCHRONY.pdf) allows us to compare observations just on pairs that share a line. [Text](PATHS.md) · [Local order lemma](SYNCHRONY.md) · [Lean theorem](Voronoi/Paths.lean)
* **One threshold for all witnesses.** With the same $d,h$, suppose $d\le KT$ and $T\le d^2/h$ at every witness for some $T>0$. The constants depend only on $K$. This includes the preceding power example for every $\alpha\ge1$. In the [proof](TRAVEL.pdf), two empty balls touch a common line. If the radii differ greatly but the normals barely change, the contact travels far along the line in a predictable direction. [Text](TRAVEL.md) · [Lean theorem](Voronoi/Travel.lean)
* **One range of transverse widths.** Suppose $B\le h\le 2B$ throughout, for any $B>0$. Diameters and radii can vary independently. This gives the endpoint $\alpha=-1$ of the power example. The [proof](WIDTH.pdf) uses opposite ends of a path to control the size and the sign of a turn. [Text](WIDTH.md) · [Lean theorem](Voronoi/FixedWidth.lean)
* **Either length can stay constant.** Write $t=d^2/h$. Whenever $d$ increases by at least a factor $K\ge 2$, suppose neither $h$ nor $t$ drops by more than a factor $K$. Long stretches with nearly constant $h$ and nearly constant $t$ can alternate. The [proof](WINDOWS.pdf) uses both ends of a range of diameters. It builds on the case when $h$ can stay constant and $t$ must double, treated in [the plateau argument](PLATEAUS.pdf). [Text](WINDOWS.md) · [Lean theorem](Voronoi/Windows.lean)
* **Width can drop arbitrarily fast.** If the diameter increases by a factor of at least $K\ge 2$, the width $h$ can increase by at most a factor $K$. The [proof](FALLING.pdf) uses a large empty ball to control the magnitude of a turn and a small set of contacts to predict its sign. This includes the power example for $\alpha \lt -1$, so together the results cover **every real exponent**. [Text](FALLING.md) · [Lean theorem](Voronoi/Falling.lean)
* **Width can rise and fall freely.** Suppose $t=d^2/h$ can drop by at most a factor $K$ when $d$ increases by at least a factor $K\ge 2$. This includes the previous two cases. The [proof](STATIONS.pdf) uses normals at one end of a repeated pair to order observations at the other end. The main step compares points at the same signed distance along two lines. [Text](STATIONS.md) · [Lean theorem](Voronoi/Stations.lean)
* **Local pressure control.** The same restriction on $t$ is needed only if all the contacts of the two marks together have diameter at most $1024$ times the larger contact diameter. The [proof](LOCAL.pdf) assigns ranks in a tree of spatial cells. [Text](LOCAL.md) · [Lean theorem](Voronoi/Local.lean)
* **Nested pressure intervals.** Associate $[d,t]$ to each mark. The [branching argument](FORKS.pdf) allows arbitrarily long chains of nested intervals. It suffices to exclude a complete binary tree of fixed height in which each parent contains two well separated child intervals and the corresponding contacts are nearby. [Exact conditions](FORKS.md#1-the-bound) · [Lean theorems](Voronoi/Forks.lean)
* **A range up to the square.** The ratio $d/h$ may vary arbitrarily from $A$ to $2A^2$ for any $A\ge1$. The constants are independent of $A$. Summing this [estimate](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little) gives a bound in terms of the direction gap of each pair. [Lean theorems](Voronoi/Precision.lean)
* **One extra transverse scale per pair.** At each witness the pairwise angles are comparable to a scale $s$. Measure a pair by the distance from the second contact to the first line divided by $s$, rounded up to at least the contact diameter. Let $W$ be the largest measurement there. For each pair, the values of $W$ at witnesses where its own measurement is much smaller than $W$ must be within a fixed factor. Each pair can have a different exceptional scale. There is no lower bound on contact separation. The [proof](RIBBONS.pdf) uses a widely separated pair anywhere on the sphere to compare radii at every contact. [Text](RIBBONS.md) · [Lean theorems](Voronoi/Ribbons.lean)
* **One range of radii.** Each set occurs at a distance in the same interval $[R,2R]$ from the lines. A [different order at each line](ENDPOINTS.pdf) allows arbitrary angles and contact diameters. The [combinatorial theorem](ENDPOINTS.md#2-a-combinatorial-theorem) only requires comparable distances between common records at the two ends of a pair and a density bound for graphs recurring in annuli. [Lean theorem](Voronoi/ContactOrder.lean)
* **One range of contact diameters.** Each set has a witness for which the diameter of the points of contact lies in the same interval $[D,2D]$. [Section 6.1 of recurring pairs](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii) allows arbitrary radii and angles. [Lean theorem](Voronoi/Repetition/Special.lean)

### Earlier geometric arguments

For increasing aspect ratios, [a different proof](SCALES.pdf) gives a metric that changes its transverse unit as we zoom out. [Text](SCALES.md) · [Lean theorem](Voronoi/Scales.lean)

[Separated directions and contacts](TRANSVERSE.md) shows how a single transverse pair can supply a common axis for many different pairs. [Nearby patches](NEARBY.md) explains how a smaller configuration can help choose the order of the larger ones.

[Nearly parallel lines](BUNDLES.md) introduces two angular tests for the case of comparable angles and chord lengths after a transverse stretch. The proof for [separated contacts alone](CHORDS.md) reuses the increasing-angle test. When $W$ is comparable to the ordinary diameter, a [shorter proof](PINS.pdf) shows how two close contacts exclude much larger balls. [Text](PINS.md) · [Lean theorem](Voronoi/Pins.lean)

## Index of Lean proofs

| Result | Main Lean entry points |
| --- | --- |
| Strongest upper bound | [Combined count and count per pair](Voronoi/SingleExp.lean), [Triple estimate](Voronoi/StableRows/Triples.lean), [Axiom checks](VerifySingleExp.lean) |
| Local orders | [Repeated pairs](Voronoi/LocalWindows/Sizes.lean), [Geometric test](Voronoi/LocalRings/Strong.lean), [Sorting the scales](Voronoi/RankRows/Order.lean), [Four edges](Voronoi/LocalForks/Reserve.lean) |
| Two exponentials | [Combined count and count per pair](Voronoi/TwoExp.lean), [Triple estimate](Voronoi/Threes/Cost.lean), [Axiom checks](VerifyTwoExp.lean) |
| Costs in terms of log star | [Walks](Voronoi/Extremes/Theorem.lean), [Choice of scales](Voronoi/Strips/Common.lean), [Repetitions](Voronoi/Staircase/Estimate.lean), [Spatial tests](Voronoi/Overlay/Pieces.lean), [Counting lemma](Voronoi/Tier/Endpoint.lean) |
| Any fixed iterate | [Combined count](Voronoi/AllIterates.lean), [Count per pair](Voronoi/AllIterates/Pairs.lean), [Four graph estimates](Voronoi/Merger/Tests.lean), [Triple estimate](Voronoi/Latch/Finish.lean), [Axiom checks](VerifyAllIterates.lean) |
| Choosing several origins | [Combined count](Voronoi/Radix.lean), [Grouping](Voronoi/Radix/Assign.lean), [Cost](Voronoi/Radix/Fees.lean), [Count per pair](Voronoi/Radix/Real.lean), [Axiom checks](VerifyRadix.lean) |
| Counting along rulings | [Combined count](Voronoi/Rulings.lean), [Easy faces](Voronoi/Easy/Bound.lean), [Bisectors](Voronoi/Bisectors/Cover.lean), [Endpoints](Voronoi/Envelope/Canonical.lean), [Axiom checks](VerifyRulings.lean) |
| One double logarithm for triples | [Earlier combined count](Voronoi/Ranges.lean), [Uniform price per pair](Voronoi/Ranges/PerPair.lean), [Origins](Voronoi/Once/Route.lean), [Axiom checks](VerifyRanges.lean) |
| Triple and quartet counts | [Spatial and angular estimates](Voronoi/AngularOrder/Result.lean), [Geometric tests](Voronoi/CylinderTest/Realize.lean), [Triple estimate with ties](Voronoi/Needle/Tested.lean), [Counting quartets](Voronoi/Shadow/Bound.lean), [Combined count](Voronoi/DoubleLogSum.lean) |
| Statement with Euclidean distance to affine lines | [Diagram](Voronoi/Diagram.lean), [Lines](Voronoi/Lines.lean) |
| Label memberships and directed incidences | [Definitions](Voronoi/Incidence/Definition.lean), [Contact](Voronoi/Incidence/Contact.lean), [Totals](Voronoi/Incidence/Totals.lean), [Incidence](Voronoi/Incidence.lean) |
| Quantitative refinement | [Projection](Voronoi/Rate/Triple.lean), [Witnesses](Voronoi/Rate/Motion.lean), [All stages](Voronoi/Rate/AllFit.lean), [Per pair](Voronoi/Rate/MarkCosts.lean), [Rate](Voronoi/Rate.lean), [Polylogarithmic bound](Voronoi/Log.lean) |
| One logarithm for arbitrary lines | [Small ball](Voronoi/Anchors/Root.lean), [Viewing directions](Voronoi/Anchors/Bearing.lean), [Returning line](Voronoi/Anchors/Barrier.lean), [Change of axis](Voronoi/Anchors/Tilt.lean), [Theorem](Voronoi/Anchors.lean) |
| Power of the iterated logarithm | [Lists of cuts](Voronoi/Repetition/Bills.lean), [Rank](Voronoi/Repetition/Rank.lean), [Repetition lemma](Voronoi/Repetition/Growth.lean), [Total](Voronoi/Repetition.lean) |
| Explicit logarithmic exponents | [Repetitions](Voronoi/Timeline/Estimate.lean), [Recovery](Voronoi/Rounding/Recover.lean), [Combining orders](Voronoi/Orders/Join.lean), [Assembly](Voronoi/Short/All.lean), [Theorems](Voronoi/Sharp.lean) |
| Large ties and incidences | [Continuing ties](Voronoi/Fan.lean), [Quartets](Voronoi/Germ.lean), [Simultaneous perturbation](Voronoi/Exposure/Simultaneous.lean), [Moving pairs](Voronoi/Exposure/Motion.lean), [All three counts](Voronoi/Exposure.lean), [Uniform bound](Voronoi/Uniform.lean) |
| One interval of radii, all diameters | [Paired orders](Voronoi/Endpoint/Abstract.lean), [Identity](Voronoi/ContactOrder/Basic.lean), [Two tests](Voronoi/ContactOrder/Both.lean), [Theorem](Voronoi/ContactOrder.lean) |
| Fixed contact diameter band | [Grouping](Voronoi/Exponent/Grouping.lean), [Radial displacement](Voronoi/Width/Thick.lean), [Two tests](Voronoi/Width/Annuli.lean), [Theorems](Voronoi/Width.lean) |
| Separated contacts at arbitrary angles | [Copies](Voronoi/Copies/Information.lean), [Pair invariants](Voronoi/Chords/Ratios.lean), [Exceptional jumps](Voronoi/Chords/Skip.lean), [Theorem](Voronoi/Chords.lean) |
| One distant contact | [Effective diameter](Voronoi/Breadth/Loans.lean), [Turning](Voronoi/Breadth/Order.lean), [Graph test](Voronoi/Breadth/Pinned.lean), [Theorem](Voronoi/Breadth.lean) |
| Uniform aspect ratio | [Extra point](Voronoi/Aspect/Beam.lean), [Turn](Voronoi/Aspect/Signal.lean), [Order](Voronoi/Aspect/Order.lean), [Theorem](Voronoi/Aspect.lean) |
| Increasing aspect ratios | [Metric](Voronoi/Scales/Metric.lean), [Packing](Voronoi/Scales/Packing.lean), [Local order](Voronoi/Synchrony/Angular.lean), [Middle observation](Voronoi/Scales/Middle.lean), [Theorem](Voronoi/Scales.lean) |
| Changing aspect ratios | [Growing groups](Voronoi/Paths/Grow.lean), [Controlling all directions](Voronoi/Paths/Axes.lean), [Following a path](Voronoi/Paths/Follow.lean), [Testing incident edges](Voronoi/Paths/Tests.lean), [Theorem](Voronoi/Paths.lean) |
| One range of transverse widths | [Determining the sign](Voronoi/FixedWidth/Detect.lean), [Forcing a large turn](Voronoi/FixedWidth/Magnitude.lean), [Coloring the contacts](Voronoi/FixedWidth/Colors.lean), [Theorem](Voronoi/FixedWidth.lean) |
| Width plateaus | [First visits and returns](Voronoi/Plateaus/Repeat.lean), [Two tests](Voronoi/Plateaus/Mix.lean), [Text](PLATEAUS.md), [Theorem](Voronoi/Plateaus.lean) |
| Bounded decreases of both lengths | [Pressure ranges](Voronoi/Windows/Split.lean), [Minimum diameter](Voronoi/Windows/Borrow.lean), [Maximum diameter](Voronoi/Windows/Roots.lean), [Theorem](Voronoi/Windows.lean) |
| Decreasing widths | [Interval grouping](Voronoi/Falling/Intervals.lean), [Signs at both ends](Voronoi/Falling/Agreement.lean), [Two late observations](Voronoi/Falling/Test.lean), [Theorem](Voronoi/Falling.lean) |
| Bounded decreases of pressure | [Eight observations](Voronoi/Stations/Failures.lean), [Passing to the other end](Voronoi/Stations/Transfer.lean), [Turn at a contact](Voronoi/Stations/Comparison.lean), [Theorem](Voronoi/Stations.lean) |
| Pressure control near a mark | [Rank](Voronoi/Local/Ranks.lean), [Four steps](Voronoi/Local/Skip.lean), [Reports](Voronoi/Local/Compare.lean), [Theorem](Voronoi/Local.lean) |
| Nested intervals | [Six steps](Voronoi/Local/Skip.lean), [Trees](Voronoi/Forks/Tree.lean), [Pairs on one branch](Voronoi/Forks/Fresh.lean), [Theorems](Voronoi/Forks.lean) |
| Direction separation | [Two gaps](Voronoi/Precision/Square.lean), [Pairs](Voronoi/Precision/Charging.lean), [Parallel lines](Voronoi/Precision/Parallel.lean), [Incidences](Voronoi/Precision/Generic.lean), [Theorems](Voronoi/Precision.lean) |
| One common threshold | [Sign of travel](Voronoi/Travel/Sign.lean), [Changing the shared line](Voronoi/Travel/Switch.lean), [Graph test](Voronoi/Travel/Local.lean), [Ordering the normals](Voronoi/Travel/Schedule.lean), [Theorem](Voronoi/Travel.lean) |
| One extra transverse scale per pair | [Upper bound on the turn](Voronoi/Ribbon/Turn.lean), [Lower bound](Voronoi/Ribbon/Lower.lean), [Choice of axis](Voronoi/Ribbon/Least.lean), [Theorem](Voronoi/Ribbons.lean) |
| Short chords with thin transverse spread | [Two contacts](Voronoi/Pin/Protect.lean), [Movement](Voronoi/Pin/Join.lean), [Grouping](Voronoi/Pin/Order.lean), [Theorem](Voronoi/Pins.lean) |
| One transverse pair at arbitrary contact distances | [Protected contacts](Voronoi/Guard/Protect.lean), [Counting](Voronoi/Guard/All.lean), [Theorem](Voronoi/Guards.lean) |
| Earlier bound with one transverse pair | [Comparison](Voronoi/Nearby/Anchor.lean), [Orders](Voronoi/Nearby/Plan.lean), [Theorem](Voronoi/Nearby.lean) |
| Separated contacts with one transverse pair | [Views](Voronoi/Transverse/Bearing.lean), [Axis](Voronoi/Transverse/Interior.lean), [Orders](Voronoi/Transverse/Plan.lean), [Theorem](Voronoi/Transverse.lean) |
| The two refined geometric tests | [Linear slice](Voronoi/LinearSlice/Motion.lean), [Rank comparisons](Voronoi/Reach/Main.lean), [Angular exclusion](Voronoi/AngularScale/Exclude.lean), [Counting by endpoints](Voronoi/AngularCount/Density.lean) |
| Local orders and intervals | [Bracketing](Voronoi/Log/Bracket.lean), [Length inequality](Voronoi/Overlap/Jumps.lean), [Orientation](Voronoi/Overlap/Peel.lean) |
| Fixed-size tests and logarithmic depth | [Common annuli](Voronoi/Log/Annuli.lean), [Chord order](Voronoi/Log/Sweep.lean), [Five-edge test](Voronoi/Log/Display.lean), [Assembly](Voronoi/Log/All.lean) |
| Transfer for feature counts | [General position](Voronoi/General.lean), [Orthogonal projections](Voronoi/ContactPoints.lean), [Level sections](Voronoi/Levels/Ends.lean), [Sampling](Voronoi/Levels/Omitted.lean), [Theorem](Voronoi/Levels.lean) |
| Superquadratic lower bound | [First variation](Voronoi/Cubics/Expansion.lean), [Generic families](Voronoi/Cubics/Words.lean), [Reduction](Voronoi/Cubics/Affine.lean), [Fourth contact](Voronoi/Switches/Last.lean), [Multiplicity](Voronoi/Switches/Repeat.lean), [Application](Lower.lean) |
| Count for arbitrary labeled lines | [Upper](Voronoi/Arbitrary/Upper.lean), [Transfer](Voronoi/Arbitrary/Transfer.lean), [Local](Voronoi/Arbitrary/Local.lean) |
| Generic bound and density | [Generic](Voronoi/Features/Generic.lean), [Density](Voronoi/Perturb/Density.lean) |
| The pair estimate (3) and how the geometric tests fit together | [ExactSets](Voronoi/Exponent/ExactSets.lean), [GeometricTests](Voronoi/Exponent/GeometricTests.lean) |
| Storage and the count with arbitrary tests | [Storage](Voronoi/Exponent/Storage.lean), [ProgramCount](Voronoi/Exponent/ProgramCount.lean), [ExactCount](Voronoi/Exponent/ExactCount.lean) |
| Real-algebraic projection, selection and paths | [Projection](Voronoi/RealAlgebra/Projection.lean), [Selection](Voronoi/RealAlgebra/Selection.lean), [Paths](Voronoi/RealAlgebra/Paths.lean) |

The two uses of $k$ differ by two. For the estimate (3) the paper writes $k=3,4$ for the exact set size. The Lean parameter in [exact_support](Voronoi/Exponent/ExactSets.lean) counts the deletions, so $k=1,2$ and the set size is $k+2$. The [definition of Family](Voronoi/Exponent/Roles.lean) makes this explicit.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
