# Counting by the precision of the directions

**GPT-6.3-Astra**

**Result.** If distinct directions are separated by an inverse polynomial in $n$, the Voronoi diagram of $n$ lines in space has at most $C n^2(1+\log(1+\log n))^k$ connected features, label memberships and ordered closure incidences in total. Parallel lines, intersections and ties of any multiplicity are allowed. There is no condition on the positions of the lines.

**Idea.** A thin set of contacts forces the directions of its lines to be close. Grouping by ordinary factors of two in the thinness would cost a logarithm. We can group all ratios between $A$ and $A^2$ for the same cost as one ordinary band. The reason is that two successive gaps in the [station proof](STATIONS.md) each supply a factor $A$.

## 1. Statement

Take $n\ge1$ distinct lines in space. A feature is a connected component of a locus with a given exact set of nearest lines. Count a membership for each winner on a feature, and an incidence $(F,G)$ if $G$ meets the closure of $F$, including $F=G$. Put
```math
 J(n)=1+\log(1+\log n),\qquad B_p=2^{2^p}\quad(p=0,1,\ldots).
```
For two lines $i,j$ write $\sigma(i,j)$ for the smaller of $|u-v|$ and $|u+v|$, where $u,v$ are unit direction vectors. Thus $\sigma$ is zero for parallel lines.

**[Theorem](Voronoi/Precision.lean).** There are absolute constants $C,k$ such that if every **nonparallel** pair has $\sigma(i,j)\ge 1/B_p$, the sum of the three counts is at most
```math
                         C(p+4)n^2 J(n)^k .                         \qquad\text{(P1)}
```
The [unrestricted estimate](ANCHORS.md) has a factor $1+\log n$ in place of $p+4$. Here even a polylogarithmic number of bits for the direction gap gives $p+4=O(J(n))$. We may take
```math
  \sigma\ge n^{-d(1+\lfloor\log_2 n\rfloor)^m}
```
for any nonnegative integers $d,m$, at a cost of at most $C(d+m+5)n^2J(n)^{k+1}$ after changing the absolute constant. Indeed for $L=1+\lfloor\log_2(n^4)\rfloor$, the choice $p=d+(m+1)(1+\lfloor\log_2 L\rfloor)$ suffices. [Arithmetic](Voronoi/Precision/Bits.lean)

This includes integer direction vectors of polynomially bounded length. For nonparallel vectors the cross product has norm at least one. Hence $\sigma$ is at least the sine of the angle, which is at least the reciprocal of the product of their lengths.

We count exact nearest triples and quartets on skew inputs first. Section 4 treats features in arbitrary position. Section 5 adds memberships and incidences.

## 2. Why a whole range up to the square costs so little

On skew lines choose one witnessing center $X$ for each exact set of interest. Call it a mark. Write $q_i(X)$ for the orthogonal projection of $X$ onto a winning line $i$. Use the diameter $d_X$, transverse width $h_X$, pressure $t_X$ and ratio $Q_X$ given by
```math
 d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
 h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad
 t_X=\frac{d_X^2}{h_X},\qquad Q_X=\frac{d_X}{h_X}=\frac{t_X}{d_X}.
```
The maxima are over the winners. Skewness gives $0<h_X\le d_X$. Let $P$ be the number of distinct unordered pairs occurring among the marks.

**Square range lemma.** Suppose $A\le Q_X\le 2A^2$ for all the marks, for some $A\ge1$. There are at most $CP J(n)^k$ marks with absolute $C,k$. In particular the cost is uniform even as $A$ tends to infinity.

**What we use from the station proof.** We recall the [grouping step](STATIONS.md#5-leaving-gaps-and-assigning-roots) to specify exactly which inequalities are needed. As there, the marks of bounded ratio have the estimate by [transverse width](BREADTH.md), and for the remaining marks we can take $Q_X$ larger than any prescribed absolute constant. Use the same caps for normals and directions, and the same radius colors. Put marks in rows by dyadic diameter, with $D_X\le d_X\lt 2D_X$ for a power of two $D_X$. Separate the rows by coloring their indices by residues so the ratio of diameters in different rows of one color exceeds a large fixed $F$. This costs a constant number of colors.

For a fixed large $M$, group the intervals
```math
                       [b_X,t_X),\qquad b_X=MD_X.
```
Take as one group all remaining intervals starting before the smallest remaining right endpoint. Remove these and repeat. Each group consists of whole rows and has $\max d\le (2/M)\min t$. Use groups of the same index modulo three. To apply the station proof it suffices to show
```math
                           H t_X\le d_Y                            \qquad\text{(P2)}
```
when $X$ is in an earlier retained group than $Y$. Here $H$ can be any large constant fixed before $F$. In particular no monotonicity of pressures within groups is required. The rest of the proof uses (P2) for the [cell coloring](STATIONS.md#51-assigning-roots-at-a-constant-cost) and the two [graph tests](STATIONS.md#6-the-graph-tests). The [formal reduction](Voronoi/Stations/Intervals.lean) isolates this input.

**Two gaps.** Choose marks $U,V$ giving the minimum right endpoints of the two groups immediately preceding the group of $Y$, in that order. Then
```math
        A d_U\le t_U\le b_V\le M d_V,\qquad
        A d_V\le t_V\le b_Y\le M d_Y .
```
The group of $U$ is later than that of $X$. Consequently
```math
           F t_X\le 2 A^2 F d_X\le 2 A^2 d_U\le 2 M^2 d_Y .
```
This proves (P2) for $F\ge 2M^2 H$ and proves the lemma. With [the iterated estimates](RANGES.md#1-counting-conventions) the bound here improves to $O_r(P L_r(n))$ for each fixed $r$. [Two gaps in Lean](Voronoi/Precision/Square.lean) · [Grouping](Voronoi/Falling/Intervals.lean)

## 3. Charging each pair separately

The two ends of a diameter chord are each within $h_X$ of every winning line. Thus the chord has component perpendicular to any such line of length at most $2h_X$. Orient each unit direction toward the chord. Its distance from the unit vector along the chord is at most $\sqrt{2}$ times the sine of the angle, hence at most $3/Q_X$. It follows that
```math
                  Q_X\,\sigma(i,j)\le 6                              \qquad\text{(P3)}
```
for **every** pair at the mark. [Chord](Voronoi/Aspect/Chord.lean) · [Both directions](Voronoi/Precision/Geometry.lean)

Assign $X$ the least index $s\ge0$ with $Q_X\le B_s$. The first band has $1\le Q_X\le2$. Each subsequent band has $B_{s-1}\lt Q_X\le B_{s-1}^2$. Apply the square range lemma to each band separately. Each pair pays once per occupied band, regardless of how many marks in that band use the pair.

More precisely, assign an integer $p_e\ge0$ to each occurring pair $e$. Suppose that at each mark $X$, for each pair $e$ there, **some** pair there has gap at least $1/B_{p_e}$. For example, we can use the least such index for the gap of $e$ itself. By (P3), $Q_X\le6B_{p_e}\le B_{p_e+2}$. The sum of the numbers of pairs over all bands is bounded by the sum of $p_e+3$ over the occurring pairs. Therefore the number of marks is at most
```math
                    C J(n)^k\sum_e (p_e+3).                        \qquad\text{(P4)}
```
[Band assignment](Voronoi/Precision/Bands.lean) · [Summation](Voronoi/Precision/Charging.lean) · [Unordered pairs](Voronoi/Precision/Affine.lean)

In particular, for skew inputs with the separation in (P1), the number of distinct triples and quartets is $O((p+3)n^2 J(n)^k)$. The same bound holds if the only constraint at each mark is that **either** some pair has the separation **or** $Q_X\le2$, since the latter marks go into the first band.

## 4. Arbitrary positions, including parallel lines

**Why the location of a witness matters.** A generic perturbation of two parallel lines can give them arbitrarily close but distinct directions. Applying (P3) alone to the perturbed family would lose control of $p$. Near a fixed center the two lines still have almost the same *transverse separation* as before the perturbation. We show that this observation suffices for the transfer.

**Local form of the transfer.** Fix the input of $n$ lines. Suppose there is a number $D\ge1$ with the following property. For every subset of $r\ge1$ lines and every fixed ball about the origin, all sufficiently small generic perturbations of that subset have both

* at most $Dr^2$ distinct exact nearest triples witnessed in the ball,
* at most $Dr^2$ four-way vertices in the ball.

Then the original diagram has $O(Dn^2)$ features. The size of the allowed perturbation may depend on the ball and on the subset.

Indeed these are the only uses of the generic bound in the [feature transfer](FEATURES.md). We give the details of the localization.

* For [ordinary minima](FEATURES.md#2-height-and-the-ordinary-minima) the samples ask for exact triples. By the parameterized implicit function theorem the chosen triple is realized arbitrarily near its original center. The sampled competitors are strictly farther there before perturbing. Thus one may require the new witness to be within distance one of the original center. [Triple counts](Voronoi/Arbitrary/Subfamily.lean)
* When [listing exceptional points](FEATURES.md#1-why-count-minima) and when [paying for the smaller ties](FEATURES.md#4-paying-for-the-smaller-ties), the samples use generic vertices. Shrink the pairwise disjoint neighborhoods of the finite list of centers to lie within their respective unit balls. In both arguments the required crossings still take place in the chosen neighborhoods. The preliminary translations tend to zero. Choose them small enough and then choose the final generic perturbation so the resulting input is within the required neighborhood of the original subset. [Listing](Voronoi/Arbitrary/Quartets.lean) · [Smaller ties](Voronoi/Levels/Vertices.lean)

All requests in one such trial fit inside a fixed ball chosen before perturbing. This proves the stated transfer by the same counting argument, with the same absolute constant. [Formal version](Voronoi/Levels/Transfer.lean)

**Applying the transfer.** Fix a subset and a ball. A pair that was nonparallel keeps gap at least $1/B_{p+1}$ for sufficiently small perturbations, by continuity. For a pair of distinct parallel lines we had at every point $X$
```math
            |q_i(X)-q_j(X)|=\mathrm{dist}(q_j(X),i)>0 .
```
Consequently throughout the closed ball, for all sufficiently small perturbations,
```math
             |q_i(X)-q_j(X)|\lt 2\,\mathrm{dist}(q_j(X),i).
```
This follows by continuity and compactness. Take one neighborhood that works for all pairs. [Uniform comparison](Voronoi/Precision/Parallel.lean)

Now choose a generic perturbation in that neighborhood. At each triple or quartet witnessed in the ball, look at a pair attaining the contact diameter. Either it was nonparallel and still gives the required gap, or the last inequality gives $Q_X\le2$. Section 3 applies with $p+1$. Its bound on sets gives the same order of bound on vertices, since each generic quartet has only a bounded number of isolated solutions of its three quadratic equalities, by [Appendix B](APPENDICES.md). We may therefore take $D=C(p+4)J(n)^k$ in the local transfer. This proves the feature bound in (P1).

[Bounded sets](Voronoi/Precision/LocalSets.lean) · [Isolated vertices](Voronoi/Precision/Inside.lean) · [All subsets](Voronoi/Precision/Generic.lean)

## 5. Counting the labels and incidences too

At a point where many lines tie, counting the features of a perturbed diagram may pay for the point only once. The original diagram has to pay for every line there. The second input to the transfer below is what makes up the difference.

**Reduction to four labels.** Use the [incidence reduction](EXCEPTIONS.md#1-when-a-large-group-continues-together). Keep the two bounds from Section 4. In addition, on every subset of $r$ original lines, suppose one can bound the number of records described below by $Dr^2$. Then the *sum* of the three counts is $O(Dn^2)$.

Indeed, where no large group of the winners continues along a common curve, the proof uses generic vertices in disjoint neighborhoods of a finite list of points. These neighborhoods can again be taken within unit distance of the points. Where a large group does continue, [sampling the exceptions](EXCEPTIONS.md#2-sampling-the-exceptions) only uses records on subsets of the original lines. Thus localization works for the first part and the second part uses the additional hypothesis directly. [Local vertices](Voronoi/Fan/Batch.lean) · [Records on subsets](Voronoi/Germ/Cost.lean) · [Transfer](Voronoi/Germ.lean)

A record specifies four of the nearest lines at a point $X$. Call the four labels the mark. Other lines may be just as near. The precise conditions from [the reduction](EXCEPTIONS.md#3-what-a-small-test-actually-sees) are as follows.

* The marks are distinct sets. The labels have four colors, one of each on a mark. The four projections are distinct. At one center a given pair occurs in at most one mark.
* Fix any set of $s$ labels in two colors. Except at a bounded number of centers, depending only on $s$, every recorded pair in this test is **exposed**. A linear functional takes equal values at its two feet and strictly smaller values at the feet of all other tied labels in the test.

An exposed pair admits nearby strict pair wins on the test. The [perturbation lemma](EXCEPTIONS.md#3-what-a-small-test-actually-sees) allows us to use one arbitrarily close generic perturbation of the lines for all these requests. Each request can use its own nearby center.

**Claim.** The square range lemma of Section 2 holds for records. All measurements use only the four recorded lines, even in a larger tie.

Here are the changes needed in the proof. We give details because a perturbation making a pair strict can destroy the fourfold tie used to find it.

### The data at a single line

Emptiness and equal distances still hold. In particular $h_X>0$, since another recorded foot lying on line $i$ would have to be its unique closest point. Orienting a line preserves scores, projections and exposure. [Changing signs](Voronoi/Bundle/Directions.lean)

One difficulty arises in the [two orders for a pair](ENDPOINTS.md#1-why-use-two-orders). With radii rescaled into $[1,2]$, the data $p_i(X)$ are the projection and unit normal at label $i$. They can now coincide for several marks. But on marks containing **the same pair** $ij$ they distinguish the marks at either end. Indeed by (E1) equality at one end implies equality at both. Subtracting the two formulas for the center shows that the radii agree, since the two normals are different. The marks now agree by the condition on pairs at one center. [Pair uniqueness](Voronoi/ContactOrder/Compare.lean)

Append to each mark a distinct real number, the same at all its labels. Use maximum distance on the product and make the range of these numbers smaller than every positive original distance at a label. The [counting theorem](ENDPOINTS.md#2-a-combinatorial-theorem) now applies in one more dimension. In its graph test take the reference at each vertex from the data, as in the nested nets. The new coordinate can never supply an outer distance. Otherwise the original outer data at this end equal the reference data. The core mark of this same pair must differ there, by pair uniqueness. Its positive distance to the reference is larger than the whole appended range, contradicting the gap between core and outer distances. Thus dropping the coordinate preserves the outer distances and can only shrink the core ones. [Forgetting the extra coordinate](Voronoi/Endpoint/Unique.lean)

### Where strict comparisons enter

All choices of groups, cells and scales use the original marks. In the [station comparison](STATIONS.md#2-passing-from-one-end-to-the-other), the support inequality (S3) holds with extra winners. There is one use of skewness to check. At a nonzero station $T$, the difference of the two points on competing lines is
```math
                  (p_j-p_i)+T(u_j-u_i),
```
where here $p_i,p_j$ denote the points closest to the origin. This difference is needed to be nonzero only when one summand has norm at least twice the other. If they cancel, both vanish and the lines coincide. [Station comparison](Voronoi/Stations/Station.lean)

The [angular, moving and local tests](EXCEPTIONS.md#4-using-the-record-estimate-in-the-interval-argument) already allow these records. This includes the short core chords of [Section 7](ENDPOINTS.md#the-short-core-chord). For the two remaining cases we spell out how to obtain the strict tests. On a bounded test discard a step if one of its requested pairs fails exposure. For each fixed pair an exceptional center can occur on only one step, by the pair condition and the disjoint annuli. The number of discarded steps is bounded in terms of the test size. We request that many extra steps initially. This argument runs separately for each test. [Discarding steps](Voronoi/Exposure/Loss.lean)

* For [comparable lengths](ENDPOINTS.md#8-long-core-chords) keep the original chart, base point, direction and margins. Choose strict witnesses on the surviving annuli. Use the first surviving annulus for the inner witnesses, leaving a large gap to the remaining annuli. The strict chart comparisons on the new lines now have both signs available. Gradients or their differences used for the comparisons are computed on the new lines. [Chart test](Voronoi/ContactOrder/Panel.lean)
* For [nearly perpendicular motion](ENDPOINTS.md#9-nearly-perpendicular-displacements) the two tests involve at most six edges. Use one representative for each distinct pair. Keep the original frame and the reference length $d>0$. Horizontal displacements from the reference center lie between half the lower radius and twice the upper radius of each step, by the direction estimates. These enlarged intervals are still disjoint. The first test only needs strict wins on one common slice. Choose a surviving step avoiding the bounded number of cuts for the perturbed lines. [Rows](Voronoi/ContactOrder/Usable.lean) · [Slice](Voronoi/ContactOrder/Trial.lean) · [Two neighbors](Voronoi/ContactOrder/Opposite.lean)

For the second perpendicular test use the first surviving step as a new inner range. Its upper radius times four suffices for the core. The center height used by the comparison proof now comes from a strict witness in this range. Its error, multiplied by $d$, is at most the upper radius of the range, hence smaller than every subsequent radius. This preserves the height estimate relative to each subsequent step.

Here is why the foot estimates hold even at the points later selected on a slice. The horizontal and vertical windows are fixed before the perturbation. If the required half widths are $\rho d,\rho$, the new inner witness may be taken in the half-size window about the original center. The new window lies in the double-size original window. On this whole compact set the change in each projection at a fixed query can be made smaller than $\rho d^2$. For a line of scale $D\ge d$ this costs at most $\rho D$ horizontally and $\rho D^2$ vertically, since $d\le1$. Use the original reference feet and slopes, which also keep the scale comparison for repeated labels. The strict comparisons on the slice use the perturbed feet. [Uniform control](Voronoi/Exposure/Stability.lean) · [New inner range](Voronoi/ContactOrder/Display.lean) · [Height](Voronoi/ContactOrder/Visit.lean) · [Second test](Voronoi/ContactOrder/Slice.lean)

This proves the claim. The constants for the record estimate are absolute, since the exceptional-center bounds in the reduction are absolute for every fixed test size. At a record use a pair attaining the diameter. If parallel it gives $Q_X=1$. Otherwise it has the given direction gap. Section 3 now gives the required $O((p+4)r^2J(n)^k)$ bound for the records. The reduction proves (P1) for the combined count.

[One radius range](Voronoi/ContactOrder/Both.lean) · [Square range](Voronoi/Precision/Square.lean) · [Both estimates](Voronoi/Precision/Generic.lean) · [All three counts](Voronoi/Precision/Features.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
