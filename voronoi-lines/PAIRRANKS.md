# Sorting scales separately on each pair

**GPT-6.3-Astra**

Imagine a table with one column for each edge of a graph. The entries are cells visited in a spatial tree. Each column has a reference point, which may depend on the column. Each cell comes within a constant times its own radius of the reference point. At each vertex, the columns of the incident edges are read in the same order of rows. There is no ordering requirement on disjoint edges.

**What happens if we sort each column independently by increasing radius?** A cell in one column may have moved arbitrarily far in the order relative to one in another column. But for incident columns, scales that are far apart in rank are far apart in magnitude and in the right order. The proof uses just the two columns at a time.

Sections 1 and 2 give the selection lemmas. The remaining sections show how to use them for the [spatial part of the proof for lines](DOUBLE.md#2-lists-paths-and-three-geometric-tests). The cost is a single exponential in a polynomial in $\log^\ast n$. One can read the lemmas without knowing that application.

## 1. Independent sorting

Use a rooted tree of spatial cells with the [net properties](STRIPS.md#1-why-few-rows-can-cross-a-scale). Each cell $A$ has a center $c(A)$ and radius $\rho(A)$ in a geometric progression of ratio 16. Centers of different cells at the same level are separated by at least their radius. Each descendant's center lies within twice the radius of the ancestor from its center. Visit parents before children, with each subtree occupying an interval.

Let the entry on edge $e$ in row $i$ be $A_{ie}$. For incident edges $e,f$, including $e=f$, assume $A_{ie}$ comes strictly before $A_{jf}$ whenever $i\lt j$. Suppose
```math
                  |c(A_{ie})-O_e|\le H \rho(A_{ie})                    \qquad (1)
```
for all $i,e$, with $H\ge1$. Write $R_e(k)$ for the $k$th smallest radius on $e$, starting at one. Use any fixed order to break ties.

**Rank lemma.** Given $K\ge1$ there is a constant $a$, depending only on $H,K$ and the dimension, with the following properties for incident $e,f$.
```math
 \begin{aligned}
       k+a\lt l&\quad\Longrightarrow\quad K R_e(k)\le R_f(l),\\
       k>a&\quad\Longrightarrow\quad |O_e-O_f|\le(2H+4)R_e(k).
 \end{aligned}                                                       \qquad (2)
```

Here is the only packing argument. Consider just the two columns. Fix a scale $u$ from the progression. Suppose many rows have an entry of radius at most $Ku$ with center within $H$ times its radius of a fixed point $O$. Replace such an entry by its ancestor of radius $u$ if it is smaller, and otherwise leave it alone. These replacements have radii between $u$ and $Ku$ and centers within $(HK+2)u$ of $O$. The points (center, radius) are separated by $u$ in the maximum metric. Let $a$ be twice a packing bound on their number.

With more than $a$ rows some replacement $A$ occurs at least three times. It must have radius $u$ since a larger replacement would be an unreplaced entry, precluded from repeating by the strict ordering between rows. **Both entries of the middle row are strict descendants of $A$**, since both lie strictly between the outer two entries in the traversal. Their radii are smaller than $u$. [Packing and the middle row](Voronoi/Strips/Inside.lean)

To prove the first implication, use $u=R_e(k)$. If $R_f(l)\lt Ku$, consider the first $l$ entries in the sorted column $f$. Remove any whose original row is among the first $k-1$ of the sorted column $e$. There remain more than $a$ original rows. In each, column $f$ supplies a small entry near $O_f$, and column $e$ has radius at least $u$. This contradicts the middle row conclusion. [Overlap](Voronoi/RankRows/Prefix.lean) · [Comparison](Voronoi/RankRows/Order.lean)

For the second implication use just the first $k$ sorted entries on $e$ and $O=O_e$. The middle row gives a cell of radius $u=R_e(k)$ covering both entries in that row in the sense of ancestry. By (1) its center is within $(H+2)u$ of each reference point. [Common cell](Voronoi/RankRows/First.lean) · [Centers](Voronoi/RankRows/Center.lean)

**How to sample.** To get $b$ rows with a gap factor $G\ge1$, take $K=(2H+4)G$. Use ranks
```math
                    (a+1),\ 2(a+1),\ \ldots,\ (b+1)(a+1).
```
Keep the first as a reserve. Write $r_{ie}$ for the radii of the remaining entries in sorted order. Then
```math
        G|O_e-O_f|\le r_{jf},\qquad G r_{ie}\le r_{jf}\quad (i\lt j).    \qquad (3)
```
The first inequality holds at every retained row, by comparison on $f$ with its own reserve. Only $O(b+1)$ initial rows were needed. The selected indices depend on the entries alone. Thus (2) and (3) work simultaneously for **every** admissible choice of reference points. [Selection](Voronoi/RankRows/Test.lean)

We are free to use the new order when the subsequent test refers only to the scales and to facts valid on every selected subfamily. In particular we must check any directed relation between observations anew. Sorting need not preserve times.

## 2. A common descendant

There is a simpler rule when all entries of a column contain a common descendant. They form a chain. In traversal order the radii decrease. Reverse the rows so they increase.

Take incident columns $e,f$. For three row indices $i\lt j\lt k$ in the reversed order, the entry on $e$ at $j$ lies between the entries on $f$ at $k$ and $i$ in the traversal. Both outer entries are in the subtree rooted at the one at $k$. The middle entry is strictly below this root. In particular for $k\ge j+2$, the entry on $f$ at $k$ strictly contains the one on $e$ at $j$, using an intervening row on $e$ and its chain. A fixed number of extra rows on one chain now gives any desired constant scale gap across the two columns.

This rule also transfers a position bound. If all the positions on one column are below every entry on it, then any later entry on an incident column after a gap of two contains all of them. There is no need to choose a common reference point for the graph.

[Reversal](Voronoi/BranchRows/Reverse.lean) · [Middle row](Voronoi/BranchRows/Middle.lean) · [Scale and containment](Voronoi/BranchRows/Scale.lean)

## 3. The lists we need for triples

Here is the quantitative version of the spatial reduction. Use [tested triples](QUARTETS.md#3-keeping-the-original-ties), with the number of labels at most $n$ and the number of pairs used equal to $P$. Call a factor **small** if bounded by $2^{(s+2)^C}$ for $s=\log^\ast n$ and a fixed $C$. A list is paid for if its total size over the pairs is at most $P$ times a small factor. We may pay directly for marks at any step. A bound on the remaining marks in terms of the number of records must be **linear** in that number, with a small multiplier.

The contacts $q_i$ are the projections of a ball center on its three nearest lines. Denote the radius by $r$, the contact diameter by $d$, the greatest distance from a contact to one of the three lines by $h$, and put $Q=d/h$, $t=dQ$. Let $xy$ be the shortest contact chord of length $\ell$ and $z$ the far label. Write $\sigma$ for the distance between the directions of $x,y$ after aligning signs and $G_{xy}$ for the greater of the distances from one of their contacts to the other line.

**Spatial reduction.** It suffices to prove a bound linear in the list size times a small factor in the [three ranges](SUFFIX.md#three-ranges), with the input lists specified there and in [the small reading case](BARRIERS.md#2-information-for-the-count). More explicitly we may assume the following.

* The roles, narrow caps of directions and inward normals, and separated dyadic radius bands of [the geometric reduction](DOUBLE.md#2-lists-paths-and-three-geometric-tests) are fixed. The estimate within one band is available with a small multiplier on the number of pairs in each subfamily.
* $Q$ is as large as required, $\ell/d,\sigma\le Q^{-100}$ and $G_{xy}\lt 10^{-40}\max(\ell/Q,\sigma d)$. Both long chords have length at least $d/2$ and transverse width at least $h/18$.
* Use a tree at the position $q_x$. The two long pairs have paid lists containing the **same** coarse cell of scale $W$, with $dQ^{2^{-34}}\le W\le dQ^{2^{-24}}$. The cell determines the index of the aspect range. Use the separations of [Section 3 of DOUBLE.md](DOUBLE.md#3-two-cells-and-a-signed-comparison).
* For $H_0=\ell/\sigma\le dQ^{0.95}$ the short pair with its radius band is paid for. For $`H_0>dQ^{0.95}`$ the short pair has a paid list with a record between the fine cell and the bottom cell, inclusive. Their scales are $10^{-20}d$ and $\ell$, rounded down to powers of 16. The greedy exclusion of [Section 4 of DOUBLE.md](DOUBLE.md#4-a-greedy-reduction-at-much-larger-diameters) is available in all cases. For $\sigma=0$ take $H_0=+\infty$.

The [normal lists](POINTLISTS.md#5-what-the-long-and-short-pairs-learn) are a further consequence at the same cost in the range $H_0\ge\Lambda t$. The formal reduction is [TripleLists.sufficient](Voronoi/TripleLists/Zones.lean). The constants regulating cap size and scale gaps can be chosen before $n$ is given.

**Proof of the first two assertions.** Apply [one band of relative widths](THINBAND.md#6-varying-the-ratio) for bounded $Q$, [the length and direction estimates](POWERRANGE.md#1-statements) with fixed exponent 101 and [the short width test](PAIRPATHS.md#1-statement) with fixed constant $10^{40}$. A chord of length at least $d/2$ already satisfies the long condition, and at most one chord is shorter. Apply the [width comparison](POWERS.md#2-a-common-counting-lemma) on the other two. A bounded partition and restriction to separated bands then work as in the earlier proof. The one-band count follows from the [local tests for a single radius range](LOCALGRIDS.md#1-the-local-test) with [short](SHORTCORE.md) and [long](LONGCORE.md) chords. It holds for every subfamily.

[Removing the special cases](Voronoi/TripleLists/Reduce.lean) · [Choosing the input](Voronoi/TripleLists/Last.lean) · [Local costs in one band](Voronoi/GateLists/Prices.lean)

## 4. Paying for named requests

We give the replacement for the counting rule in Section 2 of [DOUBLE.md](DOUBLE.md#2-lists-paths-and-three-geometric-tests). A time is a position in a traversal. A request at a time has an ordered pair of labels and a name on that pair. The number of distinct combinations of pair and name is $U$. The following test suffices.

* Take a bipartite graph on copies of the labels. Each edge has a fixed pair and name. At any vertex each physical partner occurs at most once.
* Each edge makes one request with this name per row. Only on incident edges, including each edge with itself, must earlier rows precede later rows.
* For $b$ rows, the graph has at most $J$ times as many edges as vertices, where $b$ is polynomial in $s+2$ and $J$ is small.

We require that two names on one pair cannot be interleaved for $b$ rows. That is, if both names occur at each of $b$ ordered steps, with all times of a step strictly before the next, then they agree. Disjoint runs suffice. When only three steps give uniqueness, take $b\ge3$.

**Conclusion.** One can cover the requests by individual records and directed intervals as in [the earlier rule](DOUBLE.md#what-the-counting-lemmas-give). Their total number is at most $U$ times a small factor, and at each time the number of outgoing neighbors at each label is small.

Indeed, apply the [local repetition theorem](LOCALWINDOWS.md#1-the-local-repetition-theorem) with one name for each pair and name combination. In its test two incident edges with the same physical pair would interleave. By uniqueness they have equal names, so they are the same edge. Thus we have exactly the required control of partners. [Names](Voronoi/RunLists/Keys.lean) · [Graph hypothesis](Voronoi/RunLists/Observed.lean)

Given event lists at the labels of total length $W_0$, take any subsequence of request times for each pair separated by events at both ends. Retain one witness name per chosen time. Separation persists on each name, so the total number chosen is at most a small factor times $U+JW_0$. This is the [estimate before rounding](Voronoi/RunLists/Event.lean). Use the [price and rounding argument](INTERVALS.md#2-paying-for-simultaneous-access) with individual records allowed at coincident times. Keep the two ends of each interval and split at changes of runs when required. [Ordered ends](Voronoi/CellLists/Ends.lean) · [Calendar](Voronoi/CellLists/Calendar.lean) · [Cost](Voronoi/RunLists/Budget.lean)

There are two variations.

1. For a request anywhere on a path of ancestors take the interval from top to bottom in each of two traversals with opposite child orders. On each pair select intervals greedily by earliest right endpoint, discarding all hit by that endpoint. Apply the rule to the chosen ends. We now have disjoint paths on each pair in the test. The [two traversal argument](BRANCHES.md#3-returning-to-the-tree) converts the answers to records on the path or a direction available along it from a listed start. This is purely a property of the cover. [Selection](Voronoi/CellLists/Scan.lean) · [Conversion](Voronoi/CellLists/File.lean)
2. For the initial paths we may lack a reference point on an edge. In this case prove the event estimate directly on a spatial traversal of intermediate nodes using [the local grid argument](PATHGRID.md#2-paying-for-repeated-observations). Each selected path supplies a node. Transfer events to the two ends of the paths by [the same disjoint-path argument](PATHGRID.md#3-moving-events-to-the-ends-of-the-paths). The needed test compares annuli only on incident edges. [Path list](Voronoi/PathLists/Files.lean) · [Budget](Voronoi/TrailCost/Budget.lean)

We next check all uses of graph estimates in the spatial reduction. The deductions from the resulting lists, including deletion of one label by reading a direction from a known label, are unchanged. This distinction matters because a direct application of the old graph estimates would require an order across the entire graph.

## 5. The initial paths and coarse cells

**Initial paths.** Use [the three lists of LEAPS.md](LEAPS.md#4-all-three-lists), with the following changes to the selection and comparison of rows. On a long pair the path runs between $dQ^{1/m}$ and $d$ for fixed $m=2^{36}$. On the short pair we use upper lengths $d$ and $10^{-20}d$, with lower length $\ell$. Extending the upper end of a path is allowed. All are rounded down to the grid. As in that proof we first get a cell on the path or a direction along it. We use both traversals.

In variation 2 of Section 4 use the comparison of [both ends of a path](PATHGRID.md#5-seeing-both-ends-of-a-path). After paying for [radial motion](STRIPSLICE.md#6-consequence-for-general-motions), the remaining test has one contact close to the reference point of its edge. The earlier upper length is bounded by the later lower length on incident edges, with an arbitrarily large fixed gap. This is the [pinned path reduction](POWERRANGE.md#2-a-path-with-a-return-condition), with the upper lengths just specified in place of its long upper length. Its use of the condition on returns is **after** this step. We have to recover the full pressure gap before using the turn test.

For clarity, let $a_X$ be our upper length and $w_X$ the lower length. What we need on a fixed edge is
```math
                  10^{25} t_X\le w_Y                               \qquad (4)
```
after a fixed skip. The two calculations in [LEAPS.md](LEAPS.md#2-a-shorter-path-for-one-pair) use only that edge, so apply with its own reference point.

* On the short pair we have $`a_X\ge h_X`$ and $`d_X\ell_X\le a_X^2`$. Over three observations the third upper length must exceed $10^{25}t_X$. Otherwise the [midpoint comparison](MIDPOINTS.md#2-a-nearly-fixed-midpoint-and-a-linear-law) makes the change in the sum of the two contacts smaller than the change forced by the later two lengths. One more observation gives (4). [Short return](Voronoi/TrailRows/Jump.lean)
* On the long pair put $B=Q_X^{1/m}$. Direct comparison with the first width gives $`Q_Y\ge Q_X/450`$ throughout the block. Each two steps therefore increase the diameter by at least $10^{25}B$, absorbing the constant 450 in the chosen gap. Use $m$ such increases and $B^m=Q_X$. [Long return](Voronoi/TrailRows/Return.lean)

To get (4) on a later **incident** edge, leave one more row on the first edge, then use $w\le a$ and the comparison of upper and lower lengths across the two edges. This [relay](Voronoi/TrailRows/Relay.lean) gives exactly the input of the [signed turn argument](POWERRANGE.md#3-paying-one-row-for-each-change-of-partner). Its length is polynomial in $s+2$ and the density small. The proof of the initial lists now works with variation 2. [Test](Voronoi/TrailRows/Test.lean) · [Initial lists](Voronoi/PlotLists/Initial.lean)

**Coarse cells on the long pairs.** Request the coarse cell and use as name the nonempty subset of previously listed cells below it. The [tree naming rule](RUNS.md#2-two-rules-for-a-traversal) bounds the number of names by twice the number of listed cells. With a fixed name all the positions on one edge lie below every requested cell of that edge. Use Section 2.

On the same edge from a smaller to a larger scale, (4) of [the coarse cell argument](DOUBLE.md#access-on-long-pairs) gives
```math
                d_Y\ge d_X Q_X^{300},\qquad W_X\lt d_Y .
```
To compare $X$ on one edge to a later $Z$ on an incident edge, use an intermediate $Y$ on the first edge and then a cell of still larger scale on the second, before $Z$. Thus $d_Z$ exceeds $`W_Y\ge d_Y\gg t_X`$. The first comparison of Section 2 puts every position on the two edges in an earlier, much smaller cell after a fixed skip. They are therefore arbitrarily close compared with the selected diameters. Use a reserved position on each edge as its reference. The other contact is within the diameter, and the long chord has length at least half the diameter. This is again the [turn test](Voronoi/RampRows/Bound.lean). [Transfer](Voronoi/RampRows/Transfer.lean) · [Coarse lists](Voronoi/RampRows/Stock.lean)

## 6. A local test for the short pairs

The short pair tests in [Section 3 of DOUBLE.md](DOUBLE.md#the-short-pair-test-on-a-branch) used a ball of radius $S$ containing the positions of all tested contacts. We use **one ball per edge**. It must contain both short contacts of every observation on that edge and its incident edges. Write $S_e$ for its radius. Require $S_e$ sufficiently small compared with the pressure at all those observations. We state the other hypotheses in the order of the new rows.

1. For $X$ on $e$ and a later $Z$ on an incident edge require
```math
          10^{20}\max(d_X,20S_e)^2/h_X\le t_Z .                     \qquad (5)
```
2. On each edge incident to $e$, for observations $X,Y$ of that edge in order, require (5) of [the same short pair argument](DOUBLE.md#the-short-pair-test-on-a-branch) at both short ends. In detail the signed readings decrease by at least $0.99\Delta_{XY}$ and $`r_X\Delta_{XY}\ge t_X/50`$, where $\Delta$ is the distance between the normals at that end. Also require $`r_Y\Delta_{XY}`$ sufficiently large compared with $S_e$.

These conditions give the graph bound with a constant number of rows. To see it, retain alternate rows. In comparing $X$ on $e$ to $Y$ on $f$, use a spare observation $Z$ on $f$ between them. The three observations have both short contacts in the ball of $e$. The [addition of turns](Voronoi/Interior/Join.lean) with (5), exactly as for one ball, gives at the common end
```math
    \tau_X-\tau_Y \ \ge\
        \max(0.9\Delta_{XY},\ t_X/(100r_X),\ \Delta_{ZY}/2).
```
Changing to the first short contact costs at most $`2S_e/r_X+2S_e/r_Y`$ in the normals. The last two lower bounds absorb these errors. The signs agree by applying the inequalities on one edge at both ends. [Comparison](Voronoi/DuoRows/Graph.lean)

Use the [monotone turns lemma](THINBAND.md#1-one-contact-stays-close) with pressure as its upper diameter and an observation of each edge as its initial ball. The signed reading is the common coordinate of the first normal. On $e$ every first contact is within $2S_e$ of both initial contacts of any neighbor. We can drop the radius comparison in that lemma here. It was used [just once](THINBAND.md#2-selecting-the-angular-references-locally), when a reference precedes the retained mark $Y$, to put the first contact within $c r_Y\Delta$ of the neighboring initial contacts. The second hypothesis gives this directly, since $`2S_e\le c r_Y\Delta`$ for the reference and $Y$ on $e$. This is the alternative in [TurnStars.Run](Voronoi/TurnStars/Data.lean). [Verification](Voronoi/DuoRows/Table.lean)

## 7. Getting the actual records

We follow [Sections 4–8 of DOUBLE.md](DOUBLE.md#4-a-greedy-reduction-at-much-larger-diameters). We indicate each substitution. This will account for all graph tests in that part of the proof.

**Removing similar observations.** The greedy exclusion of a much larger mark on the same short pair in the same band uses the coarse intervals, a count within one band and charges to records. All hold with the new costs. [Greedy reduction](Voronoi/GateLists/Stock.lean)

**Wide paths.** For a short record below the fine cell request the path up to $d Q^{200}$ rounded down. Use variation 1 of Section 4 with the subset of records below the fine cell as name. Section 2 applies. On an edge in order of increasing fine scales $V$ the disjoint paths give $`V_Y>d_X Q_X^{200}`$. All short contacts of that column are within 100 times the radius of **each** requested cell from its center. Indeed the shared records locate every position in that cell and have scales at least the corresponding $\ell/16$.

Choose for each edge $e$ a ball centered at a reserved cell of that edge, with radius $S_e$ equal to 1000 times its scale. Use a reserve at least two rows from the beginning. By Section 2 it contains the positions of every incident column. The same argument with the earlier cells containing the shared records bounds the lengths at the neighboring ends as well. After a constant skip, $S_e$ is as small as needed compared with every retained scale on the incident columns.

The [turn calculation on a wide path](DOUBLE.md#5-listing-the-coarse-cells-on-the-long-pairs) uses only the repeated edge. Its inequalities therefore hold for each of the balls just chosen. To check (5), take one more step on the earlier edge and then change edges. The next fine scale already exceeds $`d_X Q_X^{200}`$, while $`S_e\ll V_X`$. Use Section 6. The argument reading the two ends of long intervals now gives the coarse records on both long pairs. [Paths](Voronoi/CompassRows/Uses.lean) · [Obtaining the records](Voronoi/FineLists/Coarse.lean)

**Small turns on a long pair.** In the [subfamily with witnesses](DOUBLE.md#counting-marks-with-witnesses), request long pairs at their fine nodes with the coarse cell fixed by the name. The estimates there imply that two distinct visits of one name have different bands. The displacement of either contact between them is comparable to the sum of their diameters. Thus a reference point on the edge can be the position of a mark of least fine scale. Condition (1) holds with $H=10^{23}$. [Proximity](Voronoi/SlideRows/Near.lean)

Apply Section 1. We can now use as reference the position on the reserved observation, since it is of smaller scale than every retained observation. For the center comparison between two columns one must justify this change. One way is to compare each new reference to its original one. Their distance is bounded by $10^{23}$ times the reserved scale by the same displacement estimate. The two original references are within $2H+4$ times **either** reserved scale by (2). All these errors are arbitrarily small compared with the later retained scales by choosing $K$ large enough.

The distances of the two contacts of a retained observation from its reserved position are between its fine scale and $10^{23}$ times that scale. Here the long chord motion estimate and $\ell\ll d$ allow replacing the first short contact by the position $q_x$ at the reserve. Thus (3) gives [radial motion](STRIPSLICE.md#6-consequence-for-general-motions) by the triangle inequality. This proves the test, with length linear in the required radial length. [Contact bounds](Voronoi/SlideRows/Center.lean) · [Test](Voronoi/SlideRows/Tests.lean)

A direction serving two such incomparable fine nodes remains available throughout the earlier subtree. Consequently the [two charging rules for witnesses](DOUBLE.md#counting-marks-with-witnesses) apply with the new cost. [Formal count](Voronoi/FineLists/Witness.lean)

**Starts without a witness.** For marks having a short start between coarse and fine, name the coarse visit by the subset of starts below it. Use Section 2 again. With no witness, [the turn calculation for starts](DOUBLE.md#7-getting-the-fine-record) on an edge gives the second hypothesis of Section 6. Two steps on the first edge force the required scale increase for (5), since the index jumps at the first one and the next raises $W$ by a factor at least $Q_X^{300}$. Leave a further gap to transfer that scale to an incident column by Section 2. This pays for the starts and leaves the fine record claimed in Section 3. [Gap](Voronoi/CompassRows/Gap.lean) · [Turn](Voronoi/CompassRows/Advance.lean) · [Fine list](Voronoi/FineLists/Acquire.lean)

**Small readings.** It remains to pay for the short pairs with their bands when $H_0\le dQ^{0.95}$. Use the [grouping by nearby visits](DOUBLE.md#naming-close-visits) and the [larger scale](DOUBLE.md#count-first-at-a-larger-scale)
```math
                         dQ^{0.97}\le U\le dQ^{0.98}.
```
A coarse cell determines this ancestor. Within one group assume distinct such nodes on a pair imply distinct bands. Three interleaved rows force equality of groups by their separated $H_0$ ranges, as proved there. This is the three-step uniqueness allowed in Section 4.

Each node of a column is within 100 times its radius of **every** short contact of that column. Apply Section 1 with $H=100$. If the reserve on $e$ has radius $u$, then every short contact on every incident column is within $304u$ of the reserve center. Indeed fix a row and an end and use that contact as reference in each column. By (2) the two references are within $204u$, and the first reference is within $100u$ of the reserve center. The ranks are independent of this choice, so we can repeat the argument for each row and end. Set $S_e=1000u$. [All contacts](Voronoi/GainRows/Contact.lean)

Read the visits in increasing order of $U$. On each edge the order of bands and the turn estimates follow from the group inequalities in [that proof](DOUBLE.md#count-first-at-a-larger-scale), which compare visits by **scale**. To get (5) split by the word telling whether $`d_X\ge S_e`$ at each selected visit, then keep a constant subword in the sense of a subsequence of one value. When $`d_X\ge S_e`$ the next scale already exceeds $10^{12}t_X$. A constant number of steps suffices. When $`d_X\le S_e`$, compare every later visit $Y$ with the starting one $X$. Since $`S_e\le U_X`$,
```math
                   Q_X^{0.02}\le t_X/U_X\le U_Y/S_e\le Q_Y.
```
Each subsequent pressure increase therefore has factor at least $Q_X^{1/2500}$. After 10,000 steps the gain of $Q_X^4$ covers (5) since $`S_e/d_X\le Q_X`$. One extra scale increase on the same edge and a change of edges suffice to compare with the incident column. All these skips are absolute constants. [Steps](Voronoi/GainRows/Graph.lean) · [Words](Voronoi/GainRows/Words.lean)

Apply Section 6, then the [count at one time](RUNS.md#5-counting-triples-at-a-time). This pays first for one representative per short pair and band, then for the marks without a return to a smaller index in the same group and band. With a return we have either a witness already handled above or the extra diameter information of [the return argument](DOUBLE.md#returns-in-the-same-band). [Return](Voronoi/ReturnLists/Close.lean) · [Small readings](Voronoi/GateLists/Sorted.lean)

This proves the spatial reduction. The path lengths, numbers of classes and numbers of uses of prices and rounding require only a fixed number of additions and multiplications of small factors. In particular no selection here asks for exponentially many rows. [Combined costs](Voronoi/GateLists/Entrance.lean) · [Using the three remaining estimates](Voronoi/GateLists/Input.lean)

[VerifyRankRows.lean](VerifyRankRows.lean) · [VerifyBranchRows.lean](VerifyBranchRows.lean) · [VerifyRunLists.lean](VerifyRunLists.lean)

[VerifyGateLists.lean](VerifyGateLists.lean) · [VerifyTripleLists.lean](VerifyTripleLists.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
