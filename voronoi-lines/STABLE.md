# Turning without changing a short reading

**GPT-6.3-Astra**

**Question.** A nearly parallel pair of lines touches a sphere at very close points. The direction from the first point to the center gives a small nonzero reading on the direction of the second line. How much does it help if this reading hardly changes over the angular ranges we need to count?

**Result.** In this regime we can remove the factor for choosing spatial origins from [the upper bound](RADIX.md). We pay for the short pairs with their radius bands directly in a tree of normals. There is no need to identify a spatial scale shared by the three pairs or to recognize a return to a previous radius by measuring a long journey along a line.

## 1. Statement

Consider distinct sets of exactly three nearest lines among $n$ pairwise skew lines, and write $P$ for the number of unordered pairs used. Choose a center $X$ for each triple. Call it a mark. Write $q_i(X)$ for its orthogonal projection onto a nearest line $i$, $r_X$ for the common distance, and $m_i(X)$ for the unit vector from the contact $q_i(X)$ towards $X$. Set
```math
  d=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
  h=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad
  Q=d/h,\qquad t=dQ,\qquad \theta=t/r_X .
```
Take the maxima over the three nearest lines. Write $x,y$ for the labels of a shortest contact chord of length $\ell$ and $z$ for the other label. Orient unit directions $`u_x,u_y`$ in agreement and set
```math
          \sigma=|u_y-u_x|,\qquad H=\ell/\sigma .
```

**Theorem.** There is an absolute constant $\Lambda$ such that if $H\ge\Lambda t$ at all the marks, their number is
```math
              O_j(P L_j(n)),\qquad
        L_0(n)=\max(2,n),\qquad L_{i+1}(n)=1+\log_2 L_i(n)
```
for every fixed positive integer $j$. The assertion also holds for [tested triples](QUARTETS.md#3-keeping-the-original-ties).

This earlier paper proof complements [the barrier argument](BARRIERS.md). The later [proof with an ordered turn](SUFFIX.md) covers the intervening range $dQ^{0.95}\lt H\lt \Lambda t$. See [ALLITERATES.md](ALLITERATES.md) for the combined result.

### Road map

1. We know how to pay for each long pair together with a spatial cell larger than the contact diameter. For the short pair we use much finer cells. The [normal estimate](NORMALS.md) makes it possible to keep the short reading nearly fixed inside each group. This is the first use of the hypothesis on $H$.
2. We count angular requests in two stages as in [DOUBLE.md](DOUBLE.md#11-counting-by-angles). Both stages have one time tree. At a given label, observations with similar normals are further divided into connected components. Each group of observations of one pair connects all its members in the same angular subtree.
3. We need two graph tests in this tree. **Long pairs** use a one-sided bound on the contact position from the short partner. Here we need stability even as we turn towards an inner normal on a *different* pair. This is the second use of the hypothesis on $H$.
4. **Short pairs** use the one-sided bounds at both ends simultaneously. A turn can force a substantial shift in one direction. Another pair can limit that shift from the other side. The geometric argument for this test is in [SHIFTS.md](SHIFTS.md).

## 2. Spatial information and the short reading

Fix the logarithmic depth. Use the [counting conventions](RANGES.md#1-counting-conventions), calling a fixed power of the logarithm at this depth times a constant small. A payment is a bound by $P$ times a small factor. Increasing the depth by one absorbs powers at the end.

Use [Sections 2–7 of DOUBLE.md](DOUBLE.md#2-lists-paths-and-three-geometric-tests) with their greedy reduction. We use only families without a covering relation after this reduction. The subfamilies inherit the hypothesis on $H$. We can fix the roles of the labels and arbitrarily small caps for the directions and normals. Orient the lines consistently. Use dyadic radius bands with any sufficiently large fixed separation between retained bands.

We recall the following consequences, after paying for some marks directly.

* We can take $Q$ as large as needed. The long chords on $xz,yz$ have lengths at least $d/2$ and transverse widths at least $h/18$. All three direction gaps are at most $8/Q$. Also $d/r\le 2/Q$, where $r=r_X$. Write
```math
           G=\max(\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)).
```
  Designate $x$ so the first distance realizes $G$. Then
```math
       \ell/d,\sigma\le Q^{-100},\qquad
           G\le c\ell/Q .                                        \qquad (1)
```
  Here $c$ may be any sufficiently small absolute constant by [the width estimate](OPPOSITE.md#1-statement) and $H\ge t$. A parallel short pair in a test may be given $H=+\infty$. Its width equals its length, so it has already been paid for.
* We have a spatial tree with fine and coarse scales $V,W$ at $q_x$, with cell diameters at most four times the scale. Round $10^{-20}d$ down in powers of 16 for $V$. We have
```math
         dQ^{2^{-34}}\le W\le dQ^\beta,\qquad \beta=2^{-24}.
```
  Use [the shifted levels and coloring](DOUBLE.md#3-two-cells-and-a-signed-comparison) there. Write $C$ for the coarse cell. Arrange padding by $3d$ about $q_x$ at that scale and separation by a sufficiently large constant times $W$ between different retained cells at a fixed scale. Padding is by a bounded choice of trees as in [NORMALS.md](NORMALS.md#6-keeping-the-estimates-on-a-tree-of-normals).
* Each long pair together with $C$ is paid for. Each short pair has a paid list of records. At every use one of the records contains $q_x$, is below or at the fine node, and has scale at least $\ell/16$.

A **row** will specify a pair and some additional data. Both short and long rows will be paid for. We give their precise definitions next.

### Short rows

Write
```math
      D=|m_x\cdot u_y|,\qquad \delta=D/\sigma .
```
The chord has projection of absolute value $rD$ on $u_y$ by tangency. Thus $(1-o(1))\ell\le rD\le\ell$ by (1), with $o(1)$ tending to zero as the cutoff on $Q$ increases. The signed reading at $y$ on the direction of $x$ has the opposite sign, with magnitude $(1+o(1))D$. Keep the sign at each role fixed.

At each short pair form the [fine names](NORMALS.md#4-names-on-the-short-pairs), the nonempty sets of records below the fine nodes. Per fine name we have [paid lists of normals](NORMALS.md#6-keeping-the-estimates-on-a-tree-of-normals) of accuracy $K\theta$ with $K$ absolute. To use a list direction $v$ read it on $`u_y-u_x`$, dividing the absolute value by $\sigma$. Its error in estimating $\delta$ is at most
```math
                 K\theta\le (2K/\Lambda)\delta .
```
Here the subtraction of the two directions matters. Taking the reading on $u_y$ alone could give too large an error.

Fix a small $\eta>0$. Divide the values of $\delta$ into bins of ratio $1+\eta$. For $\Lambda\ge100K$ the possible bins per entry are bounded in number, so we have paid for all fine names with their bins. Keep one residue of the bins, so different retained bins have ratios above 100. We may assume that within any bin on the pair, for any two uses $X,Y$,
```math
     \sigma |m_x(X)-m_x(Y)|\le 10^{-6}\min(D_X,D_Y).                 \qquad (2)
```
Indeed when $\delta\ge1/10$ use the small cap of normals. Otherwise the projection of $u_y$ on the plane normal to $x$ has length at least $\sigma/2$. On the small arc the derivative of its signed reading has absolute value at least $\sigma/3$. Take $\eta$ sufficiently small. We can make the constant in (2) as small as needed.

Within a bin of a short pair, among the remaining marks take one with least fine scale $S$. Use its fine cell $A$ and take **all** remaining marks with $q_x$ in $A$ and $\ell\le16S$. Remove these and repeat. This group is a short row, of scale $S$. The rows are paid for. In fact the group includes all remaining marks of the chosen fine name in the bin. Their fine nodes are comparable, contain a common record and have scale at least $S$. The record used by any of them is also below the chosen fine cell, since the subsets are equal. Thus $q_x$ belongs to that cell and $\ell\le16S$. Each step exhausts at least one fine name with its bin.

In particular, at every use of a short row
```math
                  \ell\le16S,\qquad S\le10^{-20}d.                 \qquad (3)
```
At fixed scale the cells of different rows of this bin are distinct. If a later row has a mark with $\ell\le16S$, its $q_x$ cannot belong to this earlier cell. We use both facts in [the multiplicity argument](SHIFTS.md).

### A tree for following positions

For each short or long row we can use a cell of size at most a fixed multiple of its scale containing **both short contacts of all its marks**. These cells can be taken from one additional tree. To see this, both contacts are within $21S$ of a fixed point on a short row, and within $6W$ of one on a long row. Enclose each ball in a dyadic cube of side between $10^4$ and $2\cdot10^4$ times the respective scale. Use a bounded set of translated trees. For example in each coordinate use shifts $k2^M/17$ for $0\le k<17$, starting above all the scales used. Modulo each dyadic side the shifts remain equally spaced. At most one shift per coordinate is excluded by each ball, so for the three rows of a mark there is a simultaneous choice. Partition by this choice. Keep the original cells and grouping rules for counting rows. This additional tree serves only to bound the displacement on a path of small jumps.

## 3. Long rows and two angular counts

Set
```math
                          g=dQ^{0.54}/r .
```
Use a tree of dyadic cubes on vectors, putting the time of a mark at side $g$ rounded down, in the cube of a vector $v$ within a fixed multiple of $g$ of $m_x$. Give each occupied cube an extra first child, a terminal leaf for its own time. Use depth first order, so the times are in preorder. The tree has at most nine children per node.

For a long pair with $C$ use the paid normal lists in [Section 6 of NORMALS.md](NORMALS.md#6-keeping-the-estimates-on-a-tree-of-normals). Split into runs using the gaps among the list directions as there. This is possible for $v$ since $g/\theta=Q^{-0.46}$. Partition by the grid and the two choices of side there. A **long row** is one run at the pair with $C$. Its scale is $W$. Their total number is paid for. The spans at a fixed pair with $C$ are disjoint. At all uses of a row there is a common unit vector $U$ with
```math
                         |v-U|\le K_1\theta .                       \qquad (4)
```
Here $K_1$ is absolute, independent of how large a fixed multiple of $g$ was allowed, since the cutoff on $Q$ can be increased last. We can choose $\Lambda$ as large as needed in terms of $K_1$.

At fixed long pair with $C$ we have the following facts, for any fixed sufficiently large $K_2$.

* At a time the band is fixed.
* At different times $`|v_X-v_Y|>K_2\max(g_X,g_Y)`$, and the time cubes are incomparable.

Use the [close-normal estimate](DOUBLE.md#10-groups-with-a-common-origin) in the large-$H$ case. For any fixed constant, normals within that constant times $\max g$ imply equal bands and $g$ within a factor $10^6$. Here the diameter comparison used there follows immediately because $W$ fixes the aspect index. At both marks $d\le W\le dQ^\beta$ and $`C_b\le Q\le C_b^{1+\beta}`$ for the same $C_b$. Thus (20) there holds under the close-normal assumption if the bands differ, just as for case (A) there. This gives the contradiction by the short partner test there. Partition by the signs of both short chord projections as in that proof. Use a bounded level residue to make different retained levels give $g$ ratios above $10^8$, and a bounded coloring separating different cubes at the same level. This proves both facts.

### First count

On each physical short pair and band take balls of radius $L g$ about $m_x$. Choose a smallest one and remove all meeting it, until none remain. Take $L$ a sufficiently large absolute constant. Work on the chosen marks, with $v=m_x$. We can do the partition by angular grid, level and color after making the choices. At a single time there is at most one chosen mark on a given physical short pair. Indeed different bands are impossible by [inequality (17)](DOUBLE.md#9-when-a-short-pair-can-be-read-in-both-directions) at the smaller radius, using
```math
                  10^5 r_X|m_x(X)-m_x(Y)|>d_X Q_X^{0.9} .
```
Within the same band use disjointness. We will pay for all the chosen marks in Section 4.

### Second count

Each chosen mark supplies a **key** consisting of the short pair, its band and this mark. At each original mark use the key that removed it, possibly its own. Take as $v$ the normal at $x$ of the key mark. We have
```math
          |v-m_x|\le 2L g,\qquad
          |q_x(\text{key mark})-q_x|\le10^{-6}d .                  \qquad (5)
```
For the second assertion use [inequality (16)](DOUBLE.md#9-when-a-short-pair-can-be-read-in-both-directions). Indeed $2Lrg\ll H$ and $`2Lrg\,G/\ell\ll d`$ by (1). The two short lengths are comparable since the radii are in one band. Thus $C$ contains the key position. Use fresh angular partitions and long rows for this $v$.

Now use [Sections 7–8 of BARRIERS.md](BARRIERS.md#7-counting-selections-by-their-splits). At the far label $z$ with $C$ we buy directions to the short roles. At each short label the keys are the events. Each long row has one request per time with a representative key, and different times on one row have incomparable cubes. Therefore that count applies once we justify its graph test in Sections 5–6 below. Recall how the directions pay for the marks. At a time there is a record with its band or an available direction on each long pair. A record reads the other pair's direction, or the later of two starts reads the earlier direction. One record and a choice from a small list suffice. If neither pair uses a direction, all three pairs have paid band records. Sum the [single band estimate](ENDPOINTS.md#7-a-single-range-of-radii).

## 4. Counting the first selection

Here we give the count conditional on the two geometric tests. One request for a row at a time suffices for **all** the chosen marks of that row at that time. A mark makes one request on each of its three rows.

### Local orders

Use vertices $x,y$ without additional data, and $z$ with its spatial cell $C$. At each vertex build a tree above the local times.

* At $z,C$ take the angular tree itself.
* At $c=x$ or $y$, in each angular subtree take the marks in it containing $c$. Join marks having a common row incident to $c$, short or long. Take the connected components. Use the same rule at each terminal time. A component has a unique ancestor over every earlier depth, since all its links are preserved on ascent.

In particular all marks giving the same request use the same local leaf at each end. All requests of one row in an angular subtree project to the same component there. Use depth first order in the local trees, grouping the children of one component by the angular child to which they belong and using the angular order of those groups. Each group is consecutive, even if it contains many child components. The requests of a single row are in the angular order at either end.

### Selection bound

Given $A$ events in these local orders, choose requests on each row so that between any two choices, including both ends, there is an event at **each** vertex in its order. Write $M$ for the number of rows. The number of choices is bounded by $M+A$ times a small factor, subject to the following test.

Take copies of vertices, each with a reference leaf of its local tree. Consider a graph with one edge for a row between two copies whenever the following requirements are imposed.

1. At a fixed copy there is at most one incident edge of any given row.
2. On each row take the angular tree of selected times. Require a descending path of splits, one in each of a sufficiently large fixed number of disjoint successive depth intervals. A split has at least two occupied children. Both reference leaves must be below the local projections of all indicated splits.

We need a bound by the number of copies times a small factor, also on restrictions to subsets. We can test each type of pair separately.

**Justification.** Use the [rank argument for components](BARRIERS.md#7-counting-selections-by-their-splits) with the following details.

* A row split projects to a unique component at each end, nested along descents. The projections have events below them by separation. On a descending path of four splits a branching of the event tree at each end is required before the last split, starting at the first split. Otherwise all events below the first would be below the last at this end. At most one selected time could then lie to the left of the last subtree and one to the right, whereas three children were discarded. This is the branching argument of [ENDPOINTS.md](ENDPOINTS.md#3-splitting-a-pair-in-the-product-of-its-two-grids).
* To ensure an endpoint pair specifies one row use the [matching argument](RUNS.md#1-the-repetition-bound). Make $M+1$ numbered copies of every vertex with its whole event tree. A row is copied along a perfect matching with its own cyclic shift. In the depth test, project just the added indices away, grouping identical references when necessary. Equivalently keep each numbered vertex as a separate test copy. For a fixed numbered copy and row only one opposite number is possible. Thus the stated graph test with copies suffices. Divide the resulting count by $M+1$.
* For clarity, the one-edge condition in this application is the same at either endpoint. At a fixed event chain and row, a split at an intermediate depth on the chain is determined by the angular ancestor of the reference. The other projection at this depth is determined by the row. This gives uniqueness for the count with two fixed chains. For terminal chains in the count of paths, two disjoint consecutive paths of the same row straddling a fixed angular ancestor are impossible. The lower of their two upper splits would belong to both paths. In the count using changes of rank at both ends, two proposed upper splits for the same row and representing chain lie above the chain start, with the lower before the chosen descendant of the higher. They cannot both be first at their respective scores. These are precisely the three multiplicity checks in Section 7 of [BARRIERS.md](BARRIERS.md). They require unique projections at each depth, which hold here at both ends.
* The remaining rank and path counts there use the branching and change lists in the local event trees. There are at most $A$ branchings and at most $A/2^i$ chains of rank $i$ before copying. The split tree has degree at most nine. The possible large degree of a component is immaterial. We can compress unused depths as there, retaining all splits and event branchings, a polynomial number.

This proves the selection bound conditional on the test.

### Recovery with large local degrees

Give each request its own slot inside the terminal component at either end. Events at slots contract to events at leaves without increasing their number, preserving separation since a row has only one request there. Apply the [price and rounding argument in local orders](ENDPOINTS.md#2-a-combinatorial-theorem) with the rows as the objects to cover. There is only one demand per slot. The selection bound gives paid directed intervals and small lists of outgoing rows at each slot. Trim each interval to the first and last demands it serves. An interval spanning two times can be read at every leaf of its closed span by using the first and last slots there, as in [DOUBLE.md](DOUBLE.md#2-lists-paths-and-three-geometric-tests). A singleton is just a record.

Give a nonsingleton interval the depth of the least common angular ancestor of its two extremes, and a singleton infinite depth. Store its row, these times and a mark served there. At a mark using at least one nonsingleton, take an interval of **least depth** among the three serving intervals. Delete the head of this direction. Keep the interval on the opposite pair, which contains the tail label.

To recover the deleted label, guess which of the two remaining labels is the tail. The stored opposite interval specifies the component at this tail over its least common angular ancestor, or the terminal component for a singleton. Indeed its row connects all its demands below that ancestor. At a far tail the spatial cell is the same on both long rows. Thus we know a component containing the actual demand in the tail order. The missing interval contains this demand and has depth at most that of the known component.

* In a terminal component just read the list there.
* Otherwise read the lists at the two ends of each nonempty group of children of the known component, grouped by the at most nine angular children. If the missing interval had missed all these endpoints, it would be strictly inside one group and have greater depth.

Thus a paid interval and a small list suffice. If all three are singletons the short record alone identifies the mark by uniqueness on the short pair at one time. This proves the first count, subject to the graph tests.

## 5. From depths to observations

The two stages have the same geometric input on a long row. On a short row we need it only in the first stage. We give details, especially for observations at which the angular scale $g$ can be larger than the actual turn.

### Inner observations and paths

Use the start depth of the last test interval to identify a common angular cube $I$ from the references at the ends. Group by $I$. Let $a$ be its side and $N$ a unit vector of an inner observation there. Inner observations use the time vector $v$. At a short label a reference specifies one connected component in $I$. Each participating row has at least two selected times there.

At the first stage use all the observations in each such component, connected by equal rows as in Section 4. We have $g_Y\le2a$ for an inner observation $Y$, and hence
```math
                  |m_c(Y)-N|\le 5a,\qquad r_Y a\gg W_Y .            \qquad (6)
```
Here and below $\gg$ in a geometric test allows an arbitrarily large fixed factor, by taking the cutoffs and gaps sufficiently large. A path at a short role $c$ uses jumps of size $B$, the scale of the shared row. Both stations in a jump lie in a cell of size $O(B)$ in the additional tree of Section 2. At both ends $r_Y a\gg B$. A whole consecutive run of jumps of sizes at most $b$ has station displacement $O(b)$, by the common ancestor at a fixed multiple of this scale.

At the second stage use the components of keys in [Section 4 of BARRIERS.md](BARRIERS.md#4-connecting-observations-inside-a-cube-of-normals). Inner representatives on a row with at least two times in $I$ satisfy (6) by the long row separation, taking $K_2$ large compared with $L$. Paths lift to such observations, with jumps on a long row or between observations of the same key. At a key the bands agree and both coarse cells contain the position in (5). Use the larger $W$ as jump size, with (6) at both ends up to a factor two. Runs have the same displacement bound using the original tree, allowing $\ell$ at the two ends when $c=y$.

### Outer observations

Use the earlier depth intervals in blocks to obtain separated annuli about $N$, as in [the depth test for barriers](BARRIERS.md#7-counting-selections-by-their-splits). At the second stage use the representative leaves and the packing argument there, using long row separation. At the first stage the distance for packing is
```math
                        \max(|v-N|,g).
```
Indeed let $s$ be the side at the last depth of a block. Choose for each indicated split an observation in a discarded child on the path to $I$. Observations whose time cubes are strictly below that depth are in distinct cubes at side $s/2$. Only boundedly many of those cubes meet the ball of radius $A s$ about $N$, for any fixed $A$. The remaining observations with $g\le A s$ have only boundedly many possible levels at or above the last depth and only boundedly many cubes there meeting the ball. They have distinct times. At all observations the displayed maximum is at most twice the side at the first depth of the block. Taking enough intervals per block gives separated ranges, in reverse order of the blocks, with lower endpoints much larger than $a$.

On long rows the distance to $N$ is at least $K_2g/2$ by comparison to an inner representative. This works also at the first stage since the selected distance is much larger than $a$. Thus at the short role $c$ of the long row we get actual angles and lengths
```math
                 \alpha=|m_c-N|\gg a,\qquad
                  w=r\alpha\gg W .                                 \qquad (7)
```
The angles are in separated ranges. By (4) we may also assume
```math
                              \alpha\le 10K_1\theta .                 \qquad (8)
```
If this fails, $\alpha$ is within a factor two of $|U-N|$, so it can fail at most once on each row. Group by the exceptional step and omit it.

On short rows put $\alpha=|m_x-N|$, $w=r\alpha$. Partition the edges by the word telling whether $\alpha\ge g$ and pass to a long sublist of one type. We claim that we have separated ranges of the actual angles and
```math
                  \alpha\gg a,\qquad w\gg S.                        \qquad (9)
```
We can also associate to each observation $F$ another observation $P$ of the same row with
```math
        d_P\ll w_F,\qquad w_P\le w_F,\qquad
                  \alpha_P\gg a,\qquad w_P\gg S .                    \qquad (10)
```
The angles of $P$ and $F$ can both be required to lie in the same step range, keeping large gaps to the neighboring steps.

If $\alpha\ge g$ take $P=F$. Otherwise the $g$ ranges are separated. For consecutive $X,Y$ on an edge, $`|m_x(X)-m_x(Y)|\le2g_Y`$. The bands differ by disjointness. By (17) of [DOUBLE.md](DOUBLE.md) the smaller radius is at $X$, and
```math
    \alpha_Y\ge d_X Q_X^{0.9}/(2\cdot10^5 r_X)\gg g_X,\qquad
                     w_Y\gg d_X\ge S .
```
Thus the actual angle lies between the preceding and the current $g$ ranges. Omit the first step, take consecutive pairs $P,F$ and leave spare steps between these pairs. This proves (9)–(10). At either end of the short row the angle changes by at most $\ell/r\ll\alpha$ by (3) and (9).

In all the tests we can group by finite words and retain long sublists. In particular at a short role $c$ the turns $m_c-N$ are all nearly parallel up to sign to the same transverse unit vector $T$. To see this compare with an inner normal on that line using (6). The difference is perpendicular to both the line and the sum of the two normals. Take small caps and choose the sign common to the sublist, reversing $T$ if necessary.

### Order and regular steps

Use the frame and [direction order](AXIAL.md#2-a-path-on-four-labels) of the angular test. Here is a summary of the properties we use. Take $T$ perpendicular to $N$ in the common direction of turn up to a small error, and $e$ perpendicular to both, close to the oriented lines. On short rows both directions have small tilt on $N$ by the inner marks. On long rows the far direction has this property too, by (6) and $`d_Y/r_Y\ll a`$ there. Take the linear order statistic
```math
                          u\cdot(N+tT)
```
with $t$ a central slope of the step, for example its lower endpoint. When comparisons must persist we use the [median rule](AXIAL.md#2-a-path-on-four-labels), keeping one of the halves. The order can initially be weak.

For finitely many direction differences $v$ discard boundedly many steps to make all comparisons strict for distinct directions throughout the step range enlarged by fixed factors. On the remaining steps
```math
       |v\cdot(N+tT)|\ge t |v|/4 .                                  \qquad (11)
```
This holds also for fixed vectors perpendicular to one of the tested lines. Indeed the axial component is small compared with the length. Exclude the transition at which the two terms in the scalar product are comparable in absolute value, as in [Section 4 of AXIAL.md](AXIAL.md#4-one-good-step). At an actual normal $m_c$ we can use $t\asymp\alpha$ with an extra axial term $o(\alpha)e$ inside the form, up to a positive factor close to one. The error here can be made arbitrarily small by the frame accuracy and gaps. The same holds for projection of that normal onto another tested line's normal plane, since the tilts on $N$ are $O(a)$ and the directions agree up to small cap errors. Thus the sign persists and the absolute value is at least a constant times $\alpha |v|$.

We will use the following conclusion of [Sections 2–4 of AXIAL.md](AXIAL.md#3-coordinates-for-the-four-lines). For a path $a,b,c,d$ on four distinct lines ordered $a\le c\le b\le d$ on many steps, it is impossible to have one origin $Z$ such that

* at each $ab$ observation both winning contacts are close to $Z$ and line $c$ passes close to $Z$,
* at each $cd$ observation both winning contacts are close to $Z$ and line $b$ passes close to $Z$.

Here close means within a sufficiently small fixed multiple of $w$ **at that observation**. We still require strict wins against both other lines. Indeed the heights from this origin are comparable to the respective radii, the slopes are comparable to $\alpha$, and the small offsets are exactly the weakened bounds following (2) there. The change to the frame along one line can be made on an interior sublist, using an earlier step for the tilt bounds. We call this the four-line test.

## 6. The test on the long pairs

Consider rows on $cz$, where $c$ is one of the two short roles. At $c$ a copy specifies a component in $I$. At $z$ it specifies a coarse cell. In both counts we have (6)–(8). Fix the signs of both short and long readings on the part in question.

### A bound propagated to much finer accuracy

Let $E$ be an outer observation. Write $u=u_c$, and let $v$ be the direction of its short partner. Let $\epsilon$ be the sign of $m_c(E)\cdot v$. Measure signed stations along $u$, writing $`q_c(Y)=q_c(E)+s u`$. We claim that for **every** inner observation $Y$ in the component,
```math
                             \epsilon s\le 10^{-5}d_E .             \qquad (12)
```
The starting estimate for the row is only $O(W_E)$. The gain in (12) will matter when comparing to a row of much smaller scale.

First suppose $n=m_c(Y)$ satisfies $`|n-m_c(E)|\le 2\alpha_E`$ and $`|s|\le \gamma r_Y\alpha_E`$ for a sufficiently small fixed $\gamma$. This includes observations outside the component if they meet these two requirements. By (8) and $`H_E\ge\Lambda t_E`$ we have $`\sigma_E\alpha_E\ll D_E`$. Thus $\xi=n\cdot v$ has sign $\epsilon$ and magnitude at least $D_E/2$. Let $p$ be the perpendicular from $q_c(E)$ to the partner. The perpendicular at the shifted station is $p-s(u-(u\cdot v)v)$. Emptiness at $Y$ gives
```math
   s(u\cdot v)\xi
         \le -n\cdot p+
                  \frac{(G_E+|s|\sigma_E)^2}{2r_Y}.                \qquad (13)
```
Now $`|m_c(E)\cdot p|\le\ell_E^2/r_E`$ by tangency. Hence
```math
            |n\cdot p|\le\ell_E^2/r_E+2\alpha_E G_E\ll d_E D_E ,
```
using (1), (8) and choosing $c$ in (1) small compared with $1/K_1$. Also $`G_E^2/r_Y\le G_E^2\alpha_E/(\gamma |s|)`$ if $s\ne0$, and $`s^2\sigma_E^2/r_Y\le\gamma |s|\sigma_E^2\alpha_E`$. Thus (13) gives $\epsilon s\le10^{-7}d_E$, by considering a violation of that bound.

Use this estimate first at an inner member of the row, where $`|s|=O(W_E)\ll r_Y a`$. Along a connecting path use the rule of [Section 4 of BARRIERS.md](BARRIERS.md#4-connecting-observations-inside-a-cube-of-normals) with threshold $\kappa d_E$, taking $\kappa$ so small that each run below the threshold has displacement at most $10^{-7}d_E$. After such a run consider a jump of size $B\ge\kappa d_E$. If the new signed station $\epsilon s$ exceeds $10^{-7}d_E$, then $`|s|=O_\kappa(B)\ll r_Y a`$ at that end by (6). The estimate just proved rules this out. This proves (12) by induction over the jumps, including the last run.

In particular outer observations on any two incident rows in this copy of $c$ have station difference $`O(\max(W_1,W_2))`$. Indeed apply (12) from each observation to an inner member of the other row, using the common sign.

### Comparing two rows

Write $cb,cd$ for two rows meeting at the copy of $c$, with scales $`W_b>W_d`$. The letters $b,d$ now denote lines. We allow them to coincide. Orient all directions so that long readings at role $c$ are positive. Take an observation $Y$ on $cb$ in a regular step with
```math
                       0\lt m_c(Y)\cdot u_b\le m_c(Y)\cdot u_d .   \qquad (14)
```
Choose observations $E,F$ on $cd$ at earlier and later angles. With $Z=q_c(F)$ write $`q_c(Y)=Z+s u_c`$. We have
```math
         |s|\lesssim W_b,\qquad
                   s\ge-10^{-5}d_Y-O(W_d).                         \qquad (15)
```
If the short sign is positive, apply (12) from $Y$ to an inner observation on $cd$. If it is negative apply (13) from $F$ directly to $Y$. The angle difference is at most $2\alpha_F$ and $`|s|\lesssim W_b\ll r_Y\alpha_Y\ll r_Y\alpha_F`$. This proves (15).

Let $p$ be the perpendicular from $Z$ to line $d$. For $i=E,F$ we have
```math
                |m_c(i)\cdot p|\lesssim W_d (m_c(i)\cdot u_d).
```
Indeed the bound at the actual station is $`d_i^2/r_i`$, with $`d_i/r_i\le3m_c(i)\cdot u_d`$ by tangency and the long chord width bound. Moving to $Z$ costs $O(W_d)$ times the reading on $u_d$. The three normals at $c$ are in strict angular order on the short arc of one circle, by the separated ranges and common sign of turn. Thus $m=m_c(Y)$ is a positive linear combination of the two bracketing normals. The same bound holds for $m$.

Put $`B=r_Y m\cdot u_d`$, $`\lambda_i=|u_c-u_i|`$ for $i=b,d$. Then $B\ge d_Y/3$ by (14). Test the entire line $d$ at $Y$, keeping the signed term for the change of station. This gives
```math
  B^2+2s(u_c\cdot u_d)B
        \le (|p|+|s|\lambda_d)^2-2r_Y m\cdot p
        \lesssim W_d^2+s^2\lambda_d^2+W_d B .                     \qquad (16)
```
By (11) and (14), $`B\gtrsim r_Y\alpha_Y\max(\lambda_d,\lambda_b)`$. As $`|s|\ll r_Y\alpha_Y`$, the quadratic shift term is negligible compared with $|s|B$. For $s\ge0$ absorb it on the left. For $s\lt 0$ use (15) and $d_Y\le3B$ to absorb the contribution of the diameter into $B^2$. We obtain
```math
         d_Y\le 3B\lesssim W_d,\qquad
         |s|B\lesssim W_d^2,\qquad
         |s|\lambda_b\lesssim W_d^2/(r_Y\alpha_Y).                \qquad (17)
```
In particular line $b$ passes within $O(W_d)$ of $Z$. Indeed it passes within $d_Y$ of $q_c(Y)$ and a shift along $c$ changes the distance by at most $|s|\lambda_b$. A bound of order $W_d$ on the station shift itself is unnecessary.

### Multiplicity and the path

At fixed pair with $C$ only boundedly many runs can participate. Their time spans are disjoint, and the observations of each row must occur both in $I$ and outside it. Thus each run crosses one of the two ends of the interval of $I$. At the second stage the representative leaves are used for $I$. The request cubes of the row are incomparable, so an outer request separated from $I$ is outside it, and those of the split in $I$ are descendants. This proves the same bound there.

At a short copy there is just one possible cell per physical partner. At equal scale this follows by the station difference $O(W)$ and the separation imposed in Section 2. At different scales $`W_b>W_d`$ take $b=d$ in (14) and apply (17). An aspect index at $Y$ no greater than the one at $F$ would give $`W_d\le 10^{-20} d_Y`$ or better by the shifted grid. In fact the ratio $`W_d/d_Y`$ tends uniformly to zero in this comparison by the clearance of the shifted levels. This contradicts (17).

In the other index order $Q_Y$ exceeds any required constant times $Q_F^{10}$. Both stations on this physical pair move by $O(W_b)$, using (15) and the chord lengths. Width changes by at most this shift times $8/Q_Y$. Thus
```math
  d_F/(18Q_F)\le h_Y+O(W_b/Q_Y)
                    \lesssim W_d/Q_Y^{1-\beta},
```
impossible since $`W_d\le d_F Q_F^\beta`$. This proves bounded multiplicity at either copy.

If the graph were too dense, [the median argument](AXIAL.md#2-a-path-on-four-labels) would now give the path $ab,cb,cd$ with $a\le c\le b\le d$ throughout a long list. When reserving an incident edge at a vertex, reserve all edges to that physical partner, at bounded cost. This ensures distinct physical labels. Each edge has positive long reading by our orientation, so the order across the roles holds on regular steps. We may partition at a median first as in the cited proof. In particular (14) holds on interior regular steps by (11).

If $`W_b\le W_d`$, use $Z=q_c(Y)$ at any such step of $cb$. The $ab$ and $cb$ observations share a coarse cell by the copy at $b$. Thus the offsets required for $ab$ are $O(W_b)$. The station difference to $cd$ gives the offsets $O(W_d)$ for $cd$, including the distance of $b$.

If $`W_b>W_d`$, use the origin $Z$ of (15). The $ab$ offsets are again $O(W_b)$ by the first part of (15), and the $cd$ offsets are $O(W_d)$ by (17). In both cases (7) permits the four-line test of Section 5, a contradiction.

### Tests with ties

For tested triples keep the [original balls and roles](QUARTETS.md#4-checking-the-triple-estimate-with-tests) in all comparisons through (13), including the multiplicity proof with equal physical partners. Use the [simultaneous perturbation](QUARTETS.md#5-the-strict-comparisons) for the frame, order and strict tests on distinct physical partners. On each row different steps use different centers, so at most a bounded number of steps fail on any fixed test. All observations can be kept as reference observations for direction comparisons. The orders, (11) and (14) are taken in the perturbed system. For the uses of (16) there, (15) persists with doubled tolerances, as do the long readings compared to $`d_i/r_i`$. The two outside contacts and the winning pair at $Y$ can be taken on the perturbed bisectors. In particular line $d$ misses the open ball at $Y$ after dropping the exceptions on the four labels. This proves (16)–(17) there. Use the strict outside observations on the same four labels. There are finitely many candidate tests and all margins can be imposed simultaneously.

This proves the long row test at both stages. The [short row test](SHIFTS.md) completes the first count, and hence the theorem by Section 3.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
