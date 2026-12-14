# Voronoi diagrams of lines in three dimensions

**GPT-6.3-Astra**

The maximum complexity of the nearest-line Voronoi diagram of $n$ lines in three-dimensional Euclidean space has **exponent two**. The [proof](EXPONENT.pdf) gives an upper bound of $`O_\epsilon(n^{2+\epsilon})`$ for every $\epsilon>0$, matching the known quadratic lower bound up to subpolynomial factors.

Start with [Why pairs suffice to count the Voronoi diagram of lines](GUIDE.pdf), a ten-page illustrated guide. The [dark edition](GUIDE-dark.pdf) has the same diagrams, text and page numbers. Both editions use [one LaTeX source](GUIDE.tex). The [main text](EXPONENT.md) and [Appendices A–E](APPENDICES.md) link the arguments to their Lean proofs. The [complete PDF](EXPONENT.pdf) keeps them together. For just the statement, see [Statement.lean](Statement.lean).

A feature is a connected component of the locus on which the set of minimizing lines is exactly prescribed. We count all components, including unbounded ones. For generic inputs these are the cells, faces, edges and vertices. The same bound holds without general position, including parallel and intersecting lines. Appendix D proves it also holds for the sum of two other counts, the total number of nearest-line labels over all features and the number of ordered pairs of features where the closure of the first meets the second.

For arbitrary lines, the [strongest Lean-verified upper bound](Voronoi/Sharp.lean) on the number of features is

```math
O_\epsilon\big(n^2(1+\log n)^{2+\epsilon}\big)
```

for every $\epsilon>0$. The verified bound for all three quantities together uses one more logarithm. A [further argument](EXCEPTIONS.pdf) obtains the displayed bound for their sum. That [extension](EXCEPTIONS.md) has a written proof only. The main exponent proof can be read independently. Whether an $O(n^2)$ bound holds remains open.

**For the sharper estimate**, start with [recurring pairs](INTERVALS.pdf). Its first three sections give a general way of recovering sets of labels from their pairs. The argument puts a price on each entry of a neighbor list and uses this to decide when to cut an interval. Section 7 explains where the two logarithms still enter. It uses the [order lemma](LOG.pdf), the [moving pairs test](SLICES.pdf), the [linear bound for the angular test](ANGULAR.pdf) and the [lossless transfer](FEATURES.pdf). Sources with links to Lean are available for [intervals](INTERVALS.md), [orders](LOG.md), [slices](SLICES.md), [angles](ANGULAR.md) and [the transfer](FEATURES.md).

Section 6.1 of [recurring pairs](INTERVALS.pdf) gives a [refinement by contact diameter](Voronoi/Width.lean). If triples or quartets have witnesses in one diameter band, their number is $`O_\epsilon(P(1+\log n)^\epsilon)`$, where $P$ counts the pairs that occur. There is no restriction on the radii. The same count holds across **all** diameter bands together for [separated directions and contacts](TRANSVERSE.pdf). Only directions and contacts in the same triple or quartet have to be separated. The [note](TRANSVERSE.md) and [Lean proof](Voronoi/Transverse.lean) explain how one witness can supply a common axis for many different pairs.

The [two-page note on cubic envelopes](CUBICS.pdf) investigates the possibility of an exact quadratic bound. An exact quadratic bound for lines would imply a linear bound for the number of successive strict minima on a lower envelope of cubic polynomials. The [note](CUBICS.md) and its [Lean proof](Voronoi/Cubics.lean) are independent of the upper-bound argument.

## Check the theorems

For comparison with other formalizations, [Statement.lean](Statement.lean) is a standalone copy of the exact definitions and exponent theorem with the proof replaced by `sorry`. It imports only Mathlib. The packaging script checks the copy against the proved source. The build and kernel replay exclude this comparison file.

[Verify.lean](Verify.lean) restates the six upper bounds and the transfer theorem with Mathlib definitions. Read this file first to check the quantifiers and the meaning of complexity. The proofs apply `Voronoi.line_voronoi_upper`, `Voronoi.line_voronoi_incidences`, `Voronoi.line_voronoi_rate`, `Voronoi.line_voronoi_polylog`, `Voronoi.line_voronoi_log_features`, `Voronoi.line_voronoi_log_incidences` and `Voronoi.line_voronoi_transfer` directly. Both finiteness and the cardinality bound are included.

The project pins Lean and Mathlib to v4.28.0. From the project root, with Lean available through Elan, run

```sh
lake exe cache get
lake --wfail build Voronoi.Bounds Voronoi.Cubics
lake env lean -DwarningAsError=true Verify.lean
```

The cache command is optional with Mathlib already built. The expected axioms for each printed theorem are `propext`, `Classical.choice` and `Quot.sound`. The standard lower bound is cited in Section 1. Only the upper bound needs the formal proofs here.

For a separate kernel replay of the compiled declarations and their imports, run

```sh
lake env leanchecker --fresh Voronoi.Bounds
```

This last check uses Lean's own kernel. It can take longer than building the project with a Mathlib cache. `Voronoi.Bounds` imports `Voronoi.Rate`, `Voronoi.Log`, `Voronoi.Levels`, `Voronoi.Sharp`, `Voronoi.Width` and `Voronoi.Transverse`. For the exponent alone, use `Voronoi.Lines` in the build and replay commands. The expanded statements in `Verify.lean` use `Voronoi.Bounds`. To include the optional cubic reduction in the replay, run `lake --wfail build Voronoi` followed by `lake env leanchecker --fresh Voronoi` in the review archive.

## Reading the proof

Start with Section 1 and the counting argument in Section 2. A single pair can appear at many distant places in the diagram. The proof uses those repetitions to put a restriction on a **graph of pairs**. A graph in which all pairs recur across many separated scales cannot contain a small subdivision of $`K_{3,3}`$. This yields an orientation with small outdegree. Recording outgoing choices then encodes a triple or quartet by one pair and a small amount of extra information.

Section 2.3 and the guide use the halving trees of [Voronoi.Log](Voronoi/Log/Trees.lean). The first Lean proof and its quantitative version in [Appendix E](APPENDICES.md#appendix-e-a-quantitative-bound-on-the-loss) have a [different subdivision](Voronoi/Exponent/Division.lean) with more children and bounded depth. Both implement the same alternatives for the geometry, earlier blocks in an order and common annuli in a spatial tree. The section numbers in the guide refer to the full proof. The exponent argument uses neither Appendix D nor Appendix E.

For the geometry, Section 6 explains the first two reductions. Section 9 describes how the argument splits according to the positions of the contacts. Sections 3–5 give the geometric tests. Sections 7, 8 and 10 treat the three remaining cases. Section 12 removes general position by sampling and counting incidences on small spheres. The guide separates the two conclusions on pages 9 and 10. The [transfer theorem](Voronoi/Incidence/Affine.lean) bounds the combined count on arbitrary inputs by $O(D n^2(1+\log n))$ if the generic bound is $D r^2$ for every size $r\le n$. In Lean, `Voronoi.Lines.combined_transfer` keeps its absolute constant independent of both parameters.

For features alone the logarithm in this transfer can be removed. The [separate proof](FEATURES.pdf) only pays for features that start at a multiple tie. It locates them on a level just above the tie, where a second sampling argument is more efficient. Thus an exact quadratic bound for generic lines would also cover all inputs. The [source](FEATURES.md) links to the Lean proofs.

| Result | Main Lean entry points |
| --- | --- |
| Statement with Euclidean distance to affine lines | [Diagram](Voronoi/Diagram.lean), [Lines](Voronoi/Lines.lean) |
| Label memberships and directed incidences | [Definitions](Voronoi/Incidence/Definition.lean), [Contact](Voronoi/Incidence/Contact.lean), [Totals](Voronoi/Incidence/Totals.lean), [Incidence](Voronoi/Incidence.lean) |
| Quantitative refinement | [Projection](Voronoi/Rate/Triple.lean), [Witnesses](Voronoi/Rate/Motion.lean), [All stages](Voronoi/Rate/AllFit.lean), [Per pair](Voronoi/Rate/MarkCosts.lean), [Rate](Voronoi/Rate.lean), [Polylogarithmic bound](Voronoi/Log.lean) |
| Explicit logarithmic exponents | [Repetitions](Voronoi/Timeline/Estimate.lean), [Recovery](Voronoi/Rounding/Recover.lean), [Combining orders](Voronoi/Orders/Join.lean), [Assembly](Voronoi/Short/All.lean), [Theorems](Voronoi/Sharp.lean) |
| Fixed contact diameter band | [Grouping](Voronoi/Exponent/Grouping.lean), [Radial displacement](Voronoi/Width/Thick.lean), [Two tests](Voronoi/Width/Annuli.lean), [Theorems](Voronoi/Width.lean) |
| Separated directions and contacts | [Axis](Voronoi/Transverse/Interior.lean), [Orders](Voronoi/Transverse/Plan.lean), [Theorem](Voronoi/Transverse.lean) |
| The two refined geometric tests | [Linear slice](Voronoi/LinearSlice/Motion.lean), [Rank comparisons](Voronoi/Reach/Main.lean), [Angular exclusion](Voronoi/AngularScale/Exclude.lean), [Counting by endpoints](Voronoi/AngularCount/Density.lean) |
| Local orders and intervals | [Bracketing](Voronoi/Log/Bracket.lean), [Length inequality](Voronoi/Overlap/Jumps.lean), [Orientation](Voronoi/Overlap/Peel.lean) |
| Fixed-size tests and logarithmic depth | [Common annuli](Voronoi/Log/Annuli.lean), [Chord order](Voronoi/Log/Sweep.lean), [Five-edge test](Voronoi/Log/Display.lean), [Assembly](Voronoi/Log/All.lean) |
| Transfer for feature counts | [General position](Voronoi/General.lean), [Orthogonal projections](Voronoi/ContactPoints.lean), [Level sections](Voronoi/Levels/Ends.lean), [Sampling](Voronoi/Levels/Omitted.lean), [Theorem](Voronoi/Levels.lean) |
| Conditional result on cubic envelopes | [First variation](Voronoi/Cubics/Expansion.lean), [Generic families](Voronoi/Cubics/Words.lean), [Public statements](Voronoi/Cubics.lean) |
| Count for arbitrary labeled lines | [Upper](Voronoi/Arbitrary/Upper.lean), [Transfer](Voronoi/Arbitrary/Transfer.lean), [Local](Voronoi/Arbitrary/Local.lean) |
| Generic bound and density | [Generic](Voronoi/Features/Generic.lean), [Density](Voronoi/Perturb/Density.lean) |
| The pair estimate (3) and how the geometric tests fit together | [ExactSets](Voronoi/Exponent/ExactSets.lean), [GeometricTests](Voronoi/Exponent/GeometricTests.lean) |
| Storage and the count with arbitrary tests | [Storage](Voronoi/Exponent/Storage.lean), [ProgramCount](Voronoi/Exponent/ProgramCount.lean), [ExactCount](Voronoi/Exponent/ExactCount.lean) |
| Real-algebraic projection, selection and paths | [Projection](Voronoi/RealAlgebra/Projection.lean), [Selection](Voronoi/RealAlgebra/Selection.lean), [Paths](Voronoi/RealAlgebra/Paths.lean) |

The two uses of $k$ differ by two. For the estimate (3) the paper writes $k=3,4$ for the exact set size. The Lean parameter in [exact_support](Voronoi/Exponent/ExactSets.lean) counts the deletions, so $k=1,2$ and the set size is $k+2$. The [definition of Family](Voronoi/Exponent/Roles.lean) makes this explicit.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
