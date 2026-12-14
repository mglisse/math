# Voronoi diagrams of lines in three dimensions

**GPT-6.3-Astra**

The maximum complexity of the nearest-line Voronoi diagram of $n$ lines in three-dimensional Euclidean space has **exponent two**. The [proof](EXPONENT.pdf) gives an upper bound of $`O_\epsilon(n^{2+\epsilon})`$ for every $\epsilon>0$, matching the known quadratic lower bound up to subpolynomial factors.

Start with [Why pairs suffice to count the Voronoi diagram of lines](GUIDE.pdf), a ten-page illustrated guide. The [dark edition](GUIDE-dark.pdf) has the same diagrams, text and page numbers. Both editions use [one LaTeX source](GUIDE.tex). The [main text](EXPONENT.md) and [Appendices A–E](APPENDICES.md) link the arguments to their Lean proofs. The [complete PDF](EXPONENT.pdf) keeps them together. For just the statement, see [Statement.lean](Statement.lean).

A **feature** is a connected component of the points with exactly the same set of nearest lines. We count unbounded components too. For generic inputs the features are the cells, faces, edges and vertices.

The [strongest combined bound in Lean](Voronoi/Anchors.lean) applies to **arbitrary lines**, including parallel and intersecting lines. Put $H=1+\log n$. For absolute constants $`C>0`$ and $k\in\mathbb N$,
```math
  \#\text{features}+\#\text{memberships}+\#\text{incidences}
    \le C n^2 H (1+\log H)^k .
```
Each nearest line of a feature contributes one membership. An incidence is an ordered pair of features for which the closure of the first meets the second. This includes the diagonal and meetings along only part of the second feature.

The [geometric refinement](ANCHORS.pdf) saves a logarithm. A single small ball meets the contact set of each mark in a group. Looking at the centers from this ball gives an order in which an earlier appearance of one line can constrain later marks even on unrelated pairs. [The proof with Lean links](ANCHORS.md) also gives the bound $C P H(1+\log H)^k$ for any collection of exact triples or quartets of skew lines using $P$ distinct pairs. Whether an $O(n^2)$ bound holds remains open.

The main exponent proof stands on its own. Appendix D extends it to memberships and incidences. The [sharper incidence argument](EXCEPTIONS.pdf) uses an extra idea. A point with many tied lines can account for many four-line sets, even if a small perturbation would break most of the ties. We keep the original sets and perturb only for comparisons involving a bounded number of labels. The [proof with Lean links](EXCEPTIONS.md) explains why this suffices.

**For the sharper estimate**, start with [recurring pairs](INTERVALS.pdf). Its first three sections give a general way of recovering sets of labels from their pairs. The argument puts a price on each entry of a neighbor list and uses this to decide when to cut an interval. Section 7 explains the two logarithms in that argument. The [repetition theorem](REPETITIONS.pdf) improves the factor that accompanies them. A second binary tree on the depths of the first lets both ends of a pair agree on cuts. The [combinatorial proof](REPETITIONS.md) can be read independently. The [new choice of origin](ANCHORS.md#2-a-small-ball-meeting-every-marked-set-of-contacts) then removes one of the two logarithms. The interval argument uses the [order lemma](LOG.pdf), the [moving pairs test](SLICES.pdf), the [linear bound for the angular test](ANGULAR.pdf) and the [lossless transfer](FEATURES.pdf). Sources with links to Lean are available for [intervals](INTERVALS.md), [orders](LOG.md), [slices](SLICES.md), [angles](ANGULAR.md) and [the transfer](FEATURES.md).

Section 6.1 of [recurring pairs](INTERVALS.pdf) gives a [refinement by contact diameter](Voronoi/Repetition/Special.lean). If triples or quartets have witnesses in one diameter band, their number is $O(P(1+\log H)^k)$, where $P$ counts the pairs that occur. There is no restriction on the radii. The same count holds across **all** diameter bands together for [separated contacts with one transverse pair](TRANSVERSE.pdf). The feet at each mark must have mutual distances at least a fixed fraction of their diameter. A fixed positive angle is required for just **one pair of directions per mark**. The [note](TRANSVERSE.md) and [Lean proof](Voronoi/Transverse.lean) explain how one witness can supply a common axis for many different pairs.

An earlier proof obtained the single logarithm with one transverse pair even for arbitrarily close contacts. [One transverse pair](NEARBY.pdf) explains how a smaller configuration can help choose the order of the larger ones. The [text](NEARBY.md) links to the [geometric proof](Voronoi/Nearby.lean). The [sharper versions of these three bounds](Voronoi/Repetition/Special.lean) use the same repetition lemma. The integer $k$ can depend on the separation constants.

The [two-page note on cubic envelopes](CUBICS.pdf) investigates the possibility of an exact quadratic bound. An exact quadratic bound for lines would imply a linear bound for the number of successive strict minima on a lower envelope of cubic polynomials. The [note](CUBICS.md) and its [Lean proof](Voronoi/Cubics.lean) are independent of the upper-bound argument.

## Check the theorems

For comparison with other formalizations, [Statement.lean](Statement.lean) is a standalone copy of the exact definitions and exponent theorem with the proof replaced by `sorry`. It imports only Mathlib. The packaging script checks the copy against the proved source. The build and kernel replay exclude this comparison file.

[Verify.lean](Verify.lean) restates the ten upper bounds and the transfer theorem using Mathlib definitions. The last example applies `Voronoi.line_voronoi_single_log` directly. Read it to check the quantifiers, finiteness statements and the three counts. The first example checks the exponent theorem alone.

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

This last check uses Lean's own kernel. It can take longer than building the project with a Mathlib cache. [Voronoi.Bounds](Voronoi/Bounds.lean) imports the exponent proof and all the refinements above. For the exponent alone, use `Voronoi.Lines` in the build and replay commands. The expanded statements in `Verify.lean` use `Voronoi.Bounds`. To include the optional cubic reduction in the replay, run `lake --wfail build Voronoi` followed by `lake env leanchecker --fresh Voronoi` in the review archive.

### Optional comparison with TCS500

[TCS0417.lean](TCS0417.lean) proves `Atlas500.B.tcs0417_yes` from `Voronoi.line_voronoi_upper` using the [original TCS-0417 statement](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Continuous.lean#L28). It converts the benchmark’s parametrized lines into affine subspaces and sends each component representative to a distinct Voronoi feature.

After `lake exe cache get`, run the optional [check-tcs0417.sh](check-tcs0417.sh) from the project root.

```sh
bash check-tcs0417.sh
```

The script fetches the pinned TCS500 revision, builds the benchmark imports in a temporary directory, checks the proof and runs `leanchecker` on it. For an offline check, pass the path to a local TCS500 Git repository containing that revision as the script’s sole argument. The default build has no TCS500 dependency.

## Reading the proof

Start with Section 1 and the counting argument in Section 2. A single pair can appear at many distant places in the diagram. The proof uses those repetitions to put a restriction on a **graph of pairs**. A graph in which all pairs recur across many separated scales cannot contain a small subdivision of $`K_{3,3}`$. This yields an orientation with small outdegree. Recording outgoing choices then encodes a triple or quartet by one pair and a small amount of extra information.

Section 2.3 and the guide use the halving trees of [Voronoi.Log](Voronoi/Log/Trees.lean). The first Lean proof and its quantitative version in [Appendix E](APPENDICES.md#appendix-e-a-quantitative-bound-on-the-loss) have a [different subdivision](Voronoi/Exponent/Division.lean) with more children and bounded depth. Both implement the same alternatives for the geometry, earlier blocks in an order and common annuli in a spatial tree. The section numbers in the guide refer to the full proof. The exponent argument uses neither Appendix D nor Appendix E.

For the geometry, Section 6 explains the first two reductions. Section 9 describes how the argument splits according to the positions of the contacts. Sections 3–5 give the geometric tests. Sections 7, 8 and 10 treat the three remaining cases. Section 12 removes general position by sampling and counting incidences on small spheres. The guide separates the two conclusions on pages 9 and 10. The [transfer theorem](Voronoi/Incidence/Affine.lean) bounds the combined count on arbitrary inputs by $O(D n^2(1+\log n))$ if the generic bound is $D r^2$ for every size $r\le n$. In Lean, `Voronoi.Lines.combined_transfer` keeps its absolute constant independent of both parameters.

For features alone the logarithm in this transfer can be removed. The [separate proof](FEATURES.pdf) only pays for features that start at a multiple tie. It locates them on a level just above the tie, where a second sampling argument is more efficient. Thus an exact quadratic bound for generic lines would also cover all inputs. The [source](FEATURES.md) links to the Lean proofs. The stronger estimate for the sum uses additional geometric information about the quartets. A lossless transfer for incidences from a generic bound alone is still open.

| Result | Main Lean entry points |
| --- | --- |
| Statement with Euclidean distance to affine lines | [Diagram](Voronoi/Diagram.lean), [Lines](Voronoi/Lines.lean) |
| Label memberships and directed incidences | [Definitions](Voronoi/Incidence/Definition.lean), [Contact](Voronoi/Incidence/Contact.lean), [Totals](Voronoi/Incidence/Totals.lean), [Incidence](Voronoi/Incidence.lean) |
| Quantitative refinement | [Projection](Voronoi/Rate/Triple.lean), [Witnesses](Voronoi/Rate/Motion.lean), [All stages](Voronoi/Rate/AllFit.lean), [Per pair](Voronoi/Rate/MarkCosts.lean), [Rate](Voronoi/Rate.lean), [Polylogarithmic bound](Voronoi/Log.lean) |
| One logarithm for arbitrary lines | [Small ball](Voronoi/Anchors/Root.lean), [Viewing directions](Voronoi/Anchors/Bearing.lean), [Returning line](Voronoi/Anchors/Barrier.lean), [Change of axis](Voronoi/Anchors/Tilt.lean), [Theorem](Voronoi/Anchors.lean) |
| Power of the iterated logarithm | [Lists of cuts](Voronoi/Repetition/Bills.lean), [Rank](Voronoi/Repetition/Rank.lean), [Repetition lemma](Voronoi/Repetition/Growth.lean), [Total](Voronoi/Repetition.lean) |
| Explicit logarithmic exponents | [Repetitions](Voronoi/Timeline/Estimate.lean), [Recovery](Voronoi/Rounding/Recover.lean), [Combining orders](Voronoi/Orders/Join.lean), [Assembly](Voronoi/Short/All.lean), [Theorems](Voronoi/Sharp.lean) |
| Large ties and incidences | [Continuing ties](Voronoi/Fan.lean), [Quartets](Voronoi/Germ.lean), [Simultaneous perturbation](Voronoi/Exposure/Simultaneous.lean), [Moving pairs](Voronoi/Exposure/Motion.lean), [All three counts](Voronoi/Exposure.lean), [Uniform bound](Voronoi/Uniform.lean) |
| Fixed contact diameter band | [Grouping](Voronoi/Exponent/Grouping.lean), [Radial displacement](Voronoi/Width/Thick.lean), [Two tests](Voronoi/Width/Annuli.lean), [Theorems](Voronoi/Width.lean) |
| One transverse pair with arbitrarily close contacts | [Comparison](Voronoi/Nearby/Anchor.lean), [Orders](Voronoi/Nearby/Plan.lean), [Theorem](Voronoi/Nearby.lean) |
| Separated contacts with one transverse pair | [Views](Voronoi/Transverse/Bearing.lean), [Axis](Voronoi/Transverse/Interior.lean), [Orders](Voronoi/Transverse/Plan.lean), [Theorem](Voronoi/Transverse.lean) |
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
