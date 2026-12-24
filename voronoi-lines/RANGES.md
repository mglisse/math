# The two powers of the double logarithm

**GPT-6.3-Astra**

For $n\ge1$ put
```math
      L_0(n)=\max(2,n),\qquad L_{r+1}(n)=1+\log_2 L_r(n),\qquad J=L_2(n).
```
For any fixed $r\ge1$ the following bounds hold.

* Any family of distinct exact nearest triples on $n$ skew lines using $P$ different pairs has size $`O_r(P J L_r(n))`$.
* On arbitrary lines, the sum of the numbers of connected features, minimizing-line memberships and ordered closure incidences is $`O_r(n^2 J^2 L_r(n))`$.

The lower bound for vertices alone is [of order $n^2\alpha(n)$](CUBICS.md) on some generic inputs. [Counting along rulings](RULINGS.md) improves the second bound to match the first up to replacing $P$ by $n^2$. [Choosing several origins](RADIX.md) saves a further divisor $L_3(n)$ for both estimates. Lean proves [the per-pair estimate](Voronoi/Ranges/PerPair.lean) and [the sum for arbitrary lines](Voronoi/Ranges.lean). [IteratedStatement.lean](IteratedStatement.lean) gives just the definitions and the latter statement.

**Where the losses occur.** Two arguments in [the proof of the double logarithm](DOUBLE.md) organize locations by scales. The first, [the square range estimate](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little), had to leave a gap large enough for a chain of order $\log n$ steps. Here the next occupied scale of a nested grid takes the place of the chain. The second, choosing a common origin, now costs just one factor $J$ overall. In this note the passage from triples to quartets squares the bound per pair. The [new passage](RULINGS.md#1-one-easy-face-suffices) uses the estimate for tested triples in Section 3 only once.

## 1. Counting conventions

Fix $r$. Call a factor **small** if bounded by $C L_r(n)^k$ for constants allowed to depend on $r$. The proof will give the stated estimates with a small factor in place of $L_r(n)$. Then apply it at $r+1$ to absorb any fixed power. The number of steps in all graph tests can depend on $r$. In particular choose the length of a test after fixing the length required for every test used inside it.

Work with [the notation for triples](DOUBLE.md#1-the-bound-and-the-central-difficulty). Take one mark per triple. Its empty ball has radius $r_X$. The three orthogonal projections of its center onto the marked lines are its contacts. Their diameter is $d$, their greatest distance to another marked line is $h$, and $Q=d/h$, $t=dQ$. Write $x,y$ for the ends of the shortest chord, of length $\ell$, and $z$ for the third label. Write $p$ for the contact on $x$ and $m$ for the inward normal there. The chords $xz,yz$ have lengths at least $d/2$.

Use [the counting rules for lists, paths and individual times](DOUBLE.md#2-lists-paths-and-three-geometric-tests). Here are the changes in the estimates they supply.

* Use [recursion on the list of depths](RECURSION.md) for all repetition counts, including the version with names. The number of times can always be taken polynomial in $n$. Keep just the occupied positions or chosen interval ends for counting. The interval construction puts directions at intermediate positions without another loss.
* Use [the agreement lemma](RECURSION.md#2-reconciling-two-lists) for synchronization as explained [there](RECURSION.md#7-other-orders-and-a-single-band-of-radii). Use [the longer walks](ITERATES.md) for moving pairs and the order lemma. The [angular](ANGULAR.md) and [cylinder](CYLINDER.md) tests have linear bounds.
* In [one band of radii](RECURSION.md#7-other-orders-and-a-single-band-of-radii) the cost per pair is small. This also applies after a common outer order with the graph test, by [composition](GUARDS.md#2-a-common-order-followed-by-local-orders), or directly by the directed intervals. At each outer time, pairs with records there pay for the marks using only such records. If a direction is used, delete its head as in the counting rules.
* The same small cost applies in [one diameter band](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii), at [one travel length](TRAVEL.md#1-statement) and for [bounded $Q$](BREADTH.md#1-statement). In the first argument both groupings cost a constant number of classes. The separated tests there and for [large diameters](INTERVALS.md#6-diameters-comparable-to-the-radius-without-a-common-chart) use moving pairs, the order lemma and angular comparisons. The travel argument adds synchronization and the single band. For bounded $Q$, [the transverse case](GUARDS.md#4-a-partition-into-radius-bands) and [assignment of a larger diameter](BREADTH.md#2-giving-a-mark-a-larger-diameter) use bounded partitions, the single band and the same tests. None of these arguments requires first separating diameter bands by a growing factor.

We can work throughout with [tested triples](QUARTETS.md#3-keeping-the-original-ties), where extra lines may touch the empty ball. As in [the strict comparisons](QUARTETS.md#5-the-strict-comparisons), each test of bounded size can have a bounded number of exceptional centers. In the new moving pairs argument a fixed walk with all the references it uses still has bounded size. Each test on this list thus misses only boundedly many layers. The same holds for any fixed number of the extra edges chosen in successive compressions. The bound can change with $r$. This is precisely the version of [the colored graph lemma](ITERATES.md#2-a-colored-graph-problem) with exceptions per walk. Repetition and agreement only count and select existing observations. They need no new strict comparisons.

## 2. A square range at constant partition cost

**[Square range lemma](Voronoi/Precision/Square.lean).** On $A\le Q\le2A^2$ the cost per pair for distinct triples or quartets is small, uniformly for $A\ge1$. This holds for tested sets too.

We can assume $A$ arbitrarily large, since Section 1 covers bounded $Q$. The [station argument](STATIONS.md) works with groups of marks arranged in order of diameter. In group $G$ write $l_G$ and $D_G$ for the least and greatest diameter. For any required large constant $B$, it suffices to obtain
```math
  B D_G \le \min_{X\in G}t_X,\qquad
  B \max_{X\in G}t_X \le l_H \quad(G\text{ before }H).
```
The first inequality leaves a common travel length in each group. The second leaves room between groups to separate observations on the same line. We can have both. For instance group diameters in intervals $[A^{i/2}, A^{(i+1)/2})$ and take one residue of $i$ modulo 8. The ratios in the first inequality are at least $\sqrt A$. In the second the ratios are at least $A^{7/2}/(2A^2)$. In Lean we get the same inequalities by [grouping intervals](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little).

**Why a fixed $B$ suffices.** The previous use of paths to assign a larger mark as root accumulated an error at every step. The new [root assignment](STATIONS.md#51-assigning-roots-at-a-constant-cost) works directly with disjoint maximal cells. A mark claims cells at a small fixed fraction of its group's least diameter. A later group can take over the mark by capturing a single contact. Padding ensures that it captures all of them. The displacement is bounded by the diameter of that one cell.

The separation needed on the same line can be much larger than the displacement allowed at the root. When coloring one small cell, look for conflicts with larger cells **at the scale of the next larger group**. Their nearby points lie in distinct cells at that scale, so packing gives a constant number of forbidden colors. The second inequality makes that scale larger than the required separation. [Coloring lemma](Voronoi/Breadth/Cells.lean) · [Bounded partition](Voronoi/Lending/Choose.lean)

Now apply the [two graph tests](STATIONS.md#6-the-graph-tests), with the estimates of Section 1. Roots in a group use the common travel length. Borrowers use radius order in a bounded number of spatial boxes. In both tests, a comparison on just one close line suffices by the [station comparison](STATIONS.md#2-passing-from-one-end-to-the-other). This proves the lemma. The same change gives a small cost throughout the [bounded pressure drop theorem](Voronoi/Stations/Intervals.lean). See [VerifyLending.lean](VerifyLending.lean) for the Lean checks.

## 3. Accounting for the remaining factor

We now follow [DOUBLE.md](DOUBLE.md). Before choosing the origin all costs are small per pair, except for calls to the final count itself. Here are details of the dependencies.

1. In the [sufficient width estimate](OPPOSITE.md), the [separated contacts](CHORDS.md) and [short chord](SHORTCHORDS.md) arguments use the counts of Section 1 and bounded partitions. Each graph estimate uses the same strict comparisons as before. In the [width](POWERS.md), [angle](TILTED.md) and [length](LENGTHS.md) estimates use Section 2 whenever one range of $Q$ is counted. Only the results on triples are needed. In particular all subsets with at least three labels used as colors are triples themselves. The exponents in those three estimates are fixed. Every residue choice depending on them costs a constant.
2. The [initial lists](LEAPS.md) and the spatial tests through [Section 9 of DOUBLE.md](DOUBLE.md#9-when-a-short-pair-can-be-read-in-both-directions) use Section 1 for the graph and repetition estimates. The shifted grid uses boundedly many residues. The number of records and intervals remains $P$ times a small factor at each step. The two angular counts in [Section 11](DOUBLE.md#11-counting-by-angles) use Section 1 again, **within a group**.
3. [Section 10](DOUBLE.md#10-groups-with-a-common-origin) assigns a whole coarse cell to one group. Thus a long pair with its cell pays once. Each short name pays for $O(J)$ groups by the dyadic grouping on the number of light edges. The subdivision by distance from an origin costs a bounded number of extra uses per name. Consequently summing the estimates of Section 11 over all groups costs $P J$ times a small factor. Both angular counts use the same groups.
4. There is no nesting of this charge. In [Section 9](DOUBLE.md#using-a-return) we use the final bound separately on representatives and on marks without a return. For the other marks the representatives supply the short pairs with their bands, used only in [Section 6](DOUBLE.md#counting-marks-with-witnesses), where the single band cost multiplies their number. The small $H$ case in [Section 8](DOUBLE.md#8-when-the-short-pair-determines-a-direction) counts the short pairs with bands already before Section 10. Finally [Section 4](DOUBLE.md#4-a-greedy-reduction-at-much-larger-diameters) uses the estimate on the family without covers only to pay for that family, access its chosen marks and sum the single band cost for the covered marks. It makes no new choice of an origin by light edges.

This gives $P J$ times a small factor for tested triples. Apply [the removal lemma and the transfer for arbitrary ties](QUARTETS.md#2-a-small-family-of-triples-controls-its-quartets) at every sample size, taking the factor at $n$ throughout. This gives $n^2 J^2$ times a small factor, as required.

## 4. Checking the factors in Lean

[The estimate on a single group](Voronoi/Once/Route.lean) uses polynomials in the prices for the geometric tests. In [Once.Cost](Voronoi/Once/Bound.lean), a larger class of functions, we allow one extra factor of the binary length of the height. This class is closed under addition and multiplication by any of the smaller prices. That suffices to check all the uses of the origin estimate. [The final triple count](Voronoi/AngularOrder/Result.lean) uses the larger class.

[The uniform bound](Voronoi/Ranges/Majorant.lean) takes a monotone upper bound at the last step, so the costs used at each stage need no monotonicity assumption. [The calculation for quartets](Voronoi/Ranges/Combined.lean) squares the polynomial before absorbing it into a single iterated logarithm. [VerifyOnce.lean](VerifyOnce.lean) and [VerifyRanges.lean](VerifyRanges.lean) check the statements and axioms.

A useful special case skips both losses. If one contact is at distance at least a fixed fraction of the contact diameter from another supporting line, [the distant-contact estimate](Voronoi/Ranges/Breadth.lean) counts even quartets at small cost per pair. This applies to [kinetic Delaunay flips](KINETIC.md#5-a-direct-count-of-quartets).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
