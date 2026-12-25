# A bound with any fixed number of logarithms

**GPT-6.3-Astra**

**Theorem.** For $n\ge1$ distinct lines in Euclidean three-space the combined number of connected Voronoi features, memberships of minimizing lines and ordered closure incidences is $`O_j(n^2 L_j(n))`$ for every fixed $j\ge1$. Here $L_0(n)=\max(2,n)$ and $`L_{j+1}(n)=1+\log_2 L_j(n)`$. We allow arbitrary positions.

**Idea.** A pair of lines can occur on many empty spheres. At a line we would like to link the observations still to come, even through changes of partner. Order the observations so that one inequality against the old partner stays useful along the whole path. This makes it possible to choose a common origin *after* reducing the problem to a few lines.

This is a guide to the geometry of the [stronger uniform bound](SINGLEEXP.md). For the shorter proof of the exponent see [GUIDE.pdf](GUIDE.pdf) and [EXPONENT.pdf](EXPONENT.pdf). The [example with many vertices](CUBICS.md) gives $\Omega(n^2\alpha(n))$, with $\alpha$ the inverse Ackermann function. The dependence of our constant on $j$ matters. We cannot substitute a growing $j$ in this theorem to get a uniform bound.

## 1. The count that suffices

A **feature** is a connected component of the set where the set of minimizing lines is exactly prescribed. Each line in that set contributes one membership. Count $(A,B)$ if the closure of feature $A$ meets feature $B$, including $A=B$. See the [standalone statement](AllIteratesStatement.lean) and [proved theorem](Voronoi/AllIterates.lean).

First consider pairwise skew lines. Take a collection of distinct triples, each of which is the **exact** set of nearest lines somewhere. At one such point put a mark. It is the center of an empty ball tangent to the three lines. Let $P$ count the different unordered pairs used in the triples. Our main estimate is
```math
                  \#\{\text{marks}\}\le P\,D(n),\qquad
                  D(n)=O_j(L_j(n)).                               \qquad (1)
```
We need this for **any subcollection**, even if $P$ is much smaller than $n^2$. The [version in Lean](Voronoi/AllIterates/Pairs.lean) also covers exact sets of four nearest lines.

### Why the factor per pair is useful

Here is the entire extra counting argument to go from triples to quartets. Take any family of exact nearest quartets using $P$ pairs. Call its different three-element subsets faces. Retain each input line independently with probability $1/2$. For each face fix a witnessing quartet. With probability $1/16$ we keep this face and lose the fourth line. Then the face is an exact nearest triple in the sample. All successful faces together use at most $P$ pairs. By (1) on smaller samples and linearity of expectation there are at most $16PD(n)$ faces.

Some pair therefore lies in at most $48D(n)$ faces. A quartet through that pair is specified by two of these faces. Erase all such quartets and repeat. The estimate on faces still holds with the **remaining** number of pairs. Each step removes a pair, so the number of quartets is $O(PD(n)^2)$. See [the removal lemma](Voronoi/Shadow/Bound.lean).

In general position the total feature count is bounded by a constant times the sum of $n^2$ and the two counts of label sets, by [the generic feature estimate](Voronoi/Features/Generic.lean). The [transfer by minima](FEATURES.md) already gives the same feature bound at arbitrary positions. For the other two counts a stronger input to (1) is needed. We return to this in Section 7.

### Keeping track of losses

Fix a depth $j$. Call a quantity **small** if bounded by $C L_j(n)^k$ for fixed $C,k$. Both can depend on $j$. A finite sum or product of small quantities is small. We will say we have **paid for** a list or family when we have bounded its size by $P$ times a small quantity. At the end run the proof at depth $j+1$. Every fixed power of $1+\log_2 x$ is $O(x)$ on $x\ge2$. This gives (1) and absorbs the square in the quartet argument as well. A monotone majorant taken at $n$ works simultaneously for the smaller samples. See [Samples.lean](Voronoi/AllIterates/Samples.lean).

## 2. What the observations tell us

Consider a mark $X$ of radius $r$. Each winning line $i$ has a contact $q_i$, the orthogonal projection of $X$ onto $i$. Let $u_i$ be a unit direction of $i$ and $`m_i=(X-q_i)/r`$ the unit normal towards the center. For two of the lines,
```math
       r\,m_i\cdot u_k=(q_k-q_i)\cdot u_k,\qquad
       2r\,m_i\cdot(q_k-q_i)=|q_k-q_i|^2 .                         \qquad (2)
```
The first identity uses orthogonality at $k$, the second tangency at both contacts. We call $`m_i\cdot u_k`$ the **reading** on the other line. A long chord almost parallel to $k$ gives a large reading relative to a short chord at the same mark.

Use the shortest contact chord for the roles $x,y$ and call the remaining line $z$. Its two pairs with $x,y$ are the long pairs. We separate roles into disjoint sets of labels, at constant cost by coloring. Write
```math
 \begin{aligned}
 d&=\max_{i,k}|q_i-q_k|, &h&=\max_{i,k}\mathrm{dist}(q_i,k),\\
 Q&=d/h,                 &t&=dQ,\qquad \theta=t/r,\\
 \ell&=|q_x-q_y|,        &\sigma&=|u_x-u_y|,\qquad H=\ell/\sigma .
 \end{aligned}
```
Orient nearly parallel directions consistently. Use $H=+\infty$ when $\sigma=0$. The estimates below only need marks with positive $r,d,h$.

### Why these scales?

On one line a turn of the normal through chordal distance $\Delta$ changes its scalar product with an old chord by at most $\Delta h$. Indeed the normal stays perpendicular to the line. For a chord of length comparable to $d$, the second identity of (2) sets the size of that scalar product at order $d^2/r$. Their balance gives the angle $\theta$. Similarly the first identity makes the short reading of order $\ell/r$ when the chord is nearly parallel to its partner. Its change is bounded by $\sigma\Delta$. Its own angular scale is therefore $H/r$. The ratio of the two scales is $H/t$.

### Input from the earlier proof

We use the following reduction. Its purpose is to isolate the cost of following a very close pair across many different radii. A **band** means a dyadic range of radii. We can retain bands with large fixed gaps between them by working in a constant number of parts.

* Within one band each subfamily is paid for in terms of **its own** pairs. See [the single band estimate](RECURSION.md#7-other-orders-and-a-single-band-of-radii).
* It suffices to treat the case where $Q$ is as large as needed, $\ell/d,\sigma\le Q^{-100}$, both long chords have length at least $d/2$, and the directions and normals lie in two fixed tiny caps. Thus the short chord is already much shorter than the transverse width $h$.
* There is a tree of spatial cells for $q_x$. Both long pairs at a mark can be given the same cell $C$ of scale $W$, with $d\ll W\ll t$. All names consisting of a long pair with $C$ are paid for. A short pair has a paid list of finer spatial names. The names can be used to group observations with nearby stations. In the case $H\ge\Lambda t$ we also have lists giving the normal to within $O(\theta)$, where $\Lambda$ is a sufficiently large absolute constant.

Here and below $\ll$ means separation by a sufficiently large fixed factor, and $\lesssim$ hides a fixed multiplier. For the precise input see [Sections 2–7 of DOUBLE.md](DOUBLE.md#2-lists-paths-and-three-geometric-tests), [the costs in RANGES.md](RANGES.md#1-counting-conventions), [the fine names](SUFFIX.md#2-information-before-ordering-the-normals) and [the normal lists](NORMALS.md). [Gate/Goal.lean](Voronoi/Gate/Goal.lean) gives the reduction in Lean.

The older approach still needed a common spatial origin. A short pair can visit many of the coarse cells, and assigning origins from the tree can cost nearly a double logarithm, even with [several origins per cell](RADIX.md). The [example in PARITY.md](PARITY.md) shows a limitation of that information alone. We will use the **relative order of turns** to find origins only for the few comparisons where they are needed.

## 3. What we ask of an ordering

Time will mean a number we assign to a mark. Several marks can have the same time. A **row** is a pair with a name. For instance, different cells $C$ on one long pair give different rows. Give a mark one row on each of its three pairs. A row is incident to its two labels, with the far label $z$ always carrying the common cell $C$ as part of its identity.

Here is the extra information we use. At a line $a$ and cutoff time $i$, keep only the marks on that line with time at least $i$. Link marks that use the same row at $a$ and take connected components. On moving the cutoff earlier, components can merge. In the applications we sometimes add more links, or keep just one component at a far label.

### The graph test

Fix a sufficiently large constant number of disjoint time intervals in increasing order. Take a bipartite graph on **copies** of lines in two roles. At each copy fix a reference mark. An edge specifies a row on its two lines, with at most a fixed number of edges of that row at each copy. On each edge require an observation in every time interval, meaning a mark on that row. Impose one more requirement.

* At the time of the last observation on an edge, at each end the reference is still present and in the component of this observation.

The same then holds at all earlier cutoffs. The test asks us to bound the number of edges by a small factor times the number of copies. It is enough here to prove a **linear** bound. For each of the two orders we need one test on long rows and one on short rows.

Why use copies? A line can have many unrelated groups of contacts. Even if the same physical pair appears more than once in the graph, at a particular copy the repeated observations can be compared through the reference. For example, take the penultimate observation on one incident edge and the last on a second. They are connected in the component at the earlier of those times. Every mark on the connecting path is still in the suffix. This is the geometric information we gain from the test.

### From the test to a count

We use two consequences of [the selection lemma](JOINT.md#2-selecting-separated-requests). On any one line, traverse the forest of suffix components, visiting the marks at a cutoff before the smaller components within it. A row appears in chronological order at each end, even when the two orders on all the marks are very different. If selected uses of the same row are separated by prescribed events in **both** orders, the total number selected is at most the number of rows plus the number of events, times a small factor.

1. **First count.** Suppose a short row and time specify at most one mark. With all three graph tests, one on each pair of roles, the marks are paid for if the rows are. This is [Rule A](JOINT.md#3-covering-the-three-rows). We apply it to a set of representatives on the short pairs.
2. **Second count.** Give each mark a key specifying its short pair and its band. Link uses of a key at each short end. Use just the two long rows. Give a mark the interval from its time to the last use of its key. Suppose overlapping intervals on a row imply the same band, and there is just one component per far vertex in each nonempty suffix. With both long tests, paid rows and paid keys suffice. This is [Rule B](JOINT.md#4-selecting-disjoint-intervals-on-a-row). For the angular order we use the version with a common far slot described below.

One point of the second rule deserves emphasis. A key need only identify a **band**. We can make a joint choice on the two long rows. Either they both contribute records of the band, or both give time intervals on which the short endpoints can be looked up at the far vertex. In the first case we have all three pairs with their band and use the single band estimate. In the second, the later start is known from one interval and belongs to both. It lets us read the missing label from a small list. [Section 5 of JOINT.md](JOINT.md#5-making-a-common-choice-on-the-two-rows) proves the simultaneous choice and bounds the lists.

## 4. Two orders

The same short comparison can succeed in two ways. If a normal might turn enough to cancel its reading on a short partner, make the turn go the other way. If the short directions are so close that any permitted turn barely changes the reading, check the change using the accuracy of the normal lists.

### Order by a coordinate of the normal

Let $H<\Lambda t$. On a common line the normals move on the unit circle in its normal plane. All the turns are nearly parallel, up to sign, to a fixed unit vector $V$ perpendicular to the centers of the two caps of Section 2. Split the marks into constantly many parts.

**Middle range.** Suppose $`dQ^{0.95}<H<\Lambda t`$. Choose the sign of $V$ so that increasing $m_x\cdot V$ increases the absolute reading on the short partner, when this reading is small relative to $\sigma$. Otherwise all turns in the cap are too small to matter. Use a time slightly **before** the observed coordinate. This lets a mark of low accuracy participate in a suffix only if its normal has advanced by enough to compensate for that uncertainty.

More precisely, round down the coordinate and subtract a fixed multiple of the rounding unit, of order $g=dQ^{0.54}/r$. The key is the physical pair $xy$ with a rounded value of $H/r$. We have
```math
                  W/r\ll g\ll H/r,\qquad H/r\le\Lambda\theta .
```
After the bounded partitions of [Section 3 of SUFFIX.md](SUFFIX.md#3-ordering-turns-and-listing-the-short-readings), a key fixes a band. The chosen representatives have at most one mark at a given time on the same short pair. Along that pair $H/r$ increases rapidly. This gives the uniqueness in the first count. Short rows of bounded station variation are formed by [grouping the fine names](SUFFIX.md#2-information-before-ordering-the-normals).

For the second count let $X,Y$ lie on a long row, in that time order, with $Y$ no later than the last use $T$ of the key of $X$. On the common line the stations at $X,T$ are close. Two one-sided station bounds, from $X$ to $Y$ and from $Y$ to $T$, put the station of $Y$ close to both. On the other hand, the normals are then too close to allow different bands without a substantial station change. This proves the [overlap condition](SUFFIX.md#5-overlap-on-a-long-row) for Rule B. Notice that $T$ can use a different long row.

**Small range.** For $H\le dQ^{0.95}$, [the short pair with its band](BARRIERS.md#2-information-for-the-count) is already paid for. Use that as the key. We need only Rule B. Choose the rounding scale of order $dQ^{0.955}/r$, now **larger** than $H/r$. Uses of the key are so close in angle that a different time on the long row cannot intervene before its last use. See [Section 2 of ACCURACY.md](ACCURACY.md#2-a-scalar-order-for-small-readings-too).

### Order by accuracy

Let $H\ge\Lambda t$. Give a mark an angular cube containing its normal, of side comparable to $\theta$. Use the level of this cube as time, with finer cubes later. The row names are chosen so the cubes on a row form a chain, using the normal lists of Section 2. Indeed the subset of a list lying in a cube is a name. Only nonempty subsets occur and they are nested or disjoint, so there are at most twice as many names as list entries. The cubes of any one name contain a common point.

On each short pair and band, choose representatives in order of increasing $\theta$. Keep a mark if its normal is separated from those already chosen by more than a sufficiently small fixed multiple of the sum of their angular scales. Give each rejected mark to the representative that first excludes it. The representative identifies the key. The first count works because a short row and level determine a cube and the [separation estimates](ACCURACY.md#4-long-rows-short-rows-and-keys) allow just one chosen mark there.

Here is the change for the second count. One long row and level fix the band. At the common far vertex both long rows of a mark see the **same slot** in the traversal. At a short end the last use of a key gives an event within the component at the time of the mark. On going to a later use of the long row, that event is outside the new component. Indeed otherwise both uses would be close in normal to the key at the required accuracies, contradicting [the three-mark comparison](ACCURACY.md#3-ordering-by-accuracy-for-large-readings). The event separates the two requests in one of two traversals of the component tree, obtained by reversing the order of the children. This gives the needed selection estimate with single slots, as proved in [Section 5 of ACCURACY.md](ACCURACY.md#5-suffixes-and-the-count).

In this order the angle of a turn in the final test is at most a fixed multiple of $\theta$. Hence its effect on the reading is $O(\sigma\theta)=O(\ell/(\Lambda r))$. This is precisely where a large $\Lambda$ helps.

## 5. Using a path of arbitrary length

Here is the geometric reason for the suffixes. On a given line a **station** is the coordinate along its unit direction $u$. Fix an old mark $E$, its contact $q$ on this line and its short partner of direction $v$. An arriving observation on the first line has contact $q+s u$. It can have a completely different partner. Let $m,n$ be the old and new contact normals and $r,R$ the radii.

### A one-sided comparison

Let $p$ be the vector from $q$ to its projection onto the old partner. Put $\Delta=|n-m|$, $\xi=n\cdot v$, $\lambda=\ell/r$, and let $G$ bound both perpendicular offsets of the old short chord. We want to use $\xi$ to control $s$. In the scalar order put $k=\sigma$. In the accuracy order with turns bounded by $2\alpha$ put $k=\lambda/(2\alpha)$. In both cases $\sigma\le k\ll1$. Set
```math
           B=\ell+G/k,\qquad D=\max(\lambda,k\Delta).
```
The parameter $k$ balances two errors. We have both $G\le kB$ and $G\Delta\le BD$.

**Station lemma.** If $\epsilon=\pm1$ with $D\le8\epsilon\xi$, then
```math
                \epsilon s\le 10^4 B
           \quad\text{provided}\quad B+|s|\le R D/k.              \qquad (3)
```
The order supplies the lower bound on the reading with a common sign for the arrivals used in a test. In the small range the turn dominates the old reading, in the middle range it preserves or increases its size up to a constant factor, and in the accuracy order it changes very little.

**Proof.** The point of the old partner closest to the new contact differs from that contact by $p-s(u-(u\cdot v)v)$. The arriving open ball misses this point. Expanding the squared distance to its center gives
```math
       n\cdot p+s(u\cdot v)\xi
         \le \frac{(G+|s|\sigma)^2}{2R}
         \le \frac{kD}{2}(B+|s|).
```
By tangency at the old mark, $2r|m\cdot p|\le\ell^2$. Thus $|n\cdot p|\le\ell\lambda/2+G\Delta\le 3BD/2$. When $\epsilon s>0$, use $u\cdot v\ge1/2$ and absorb the small multiple of $|s|D$ to obtain (3). For certain large $B$ we can choose one end of the chord where $n\cdot p$ has a definite positive lower bound. Then the conclusion improves to $\epsilon s\le-cB$ for an absolute $c>0$. This choice works for the entire suffix. See [the precise station lemma](ACCURACY.md#9-a-common-station-estimate).

### Why an inequality with a distance restriction can propagate

Fix $E$ throughout. Suppose a path in the suffix starts where (3) applies. Each jump along this path has a size $J$ that bounds its displacement up to a constant. We use two properties.

1. At the arrival the available distance $R D/k$ dominates $J$ by a sufficiently large factor.
2. Any run of jumps of sizes at most $b$ has net displacement $O(b)$, independently of its length.

For the second property the spatial tree matters. Each jump has a cell containing its two positions at the indicated scale. Consecutive cells intersect, hence one contains the other. The largest cell on a run contains all its positions. The small changes from the stored positions to the actual contacts cost $O(b)$ only at the two ends. For both properties see [the check for each kind of jump](ACCURACY.md#8-reusing-the-spatial-tree).

Write $A=10^4 B$. Choose a small constant $\kappa$ so a run of jumps smaller than $\kappa B$ costs at most $A$. After any such run starting below $A$, the signed station is at most $2A$. Consider the next jump of size $J\ge\kappa B$. If its arrival were above $A$, its signed station would lie between $A$ and $2A+O(J)$. Hence $B+|s|=O_\kappa(J)$ and (3) applies, a contradiction. Each large jump therefore restores the bound. The same proof with a smaller $\kappa$ preserves a negative upper bound $-cB$ up to a factor two.

The key is that we only need the available distance at a jump that **would cross** the bound. We never add the errors from all jumps. See [the propagation lemma](SUFFIX.md#4-how-a-bound-on-the-station-propagates) and [its formal proof](Voronoi/Propagation/Bound.lean).

## 6. The four graph estimates

At this point both counting arguments have the same outstanding obligation. A graph may contain many rows, each seen in many successive time intervals. Why must it be sparse?

### From time to angle

Extract a fixed long list of steps. On each step each row has a selected observation. We now have a common pole $N$ for the comparison, with actual angles $\alpha=|m-N|$ in a range for each step. The ranges have large gaps. At each observation $w=r\alpha$ is much larger than its row scale. Here are the two ways of getting these facts.

* In the scalar order choose an interval near which several others approach at separated distances. For an edge use its own observation in the central interval to measure the difference. Comparing normals **on the same line** makes a scalar difference control the true angle. [Section 6 of SUFFIX.md](SUFFIX.md#6-common-angles-in-the-graph-test) bounds the cost of making this central pole common.
* In the accuracy order, a smaller common cube supplies the pole. A bound on the error of approximation alone allows angle zero. Use two consecutive steps. On a given row the actual normals are separated by a fixed multiple of the finer accuracy. At least one of the two makes a sufficiently large angle with the pole. [Section 6 of ACCURACY.md](ACCURACY.md#6-finding-actual-angles) explains how to choose it so $w$ is large too.

The directions can now be ordered by their scalar products with $N+tT$, with $T$ a common direction of turn and $t$ a slope in the range of a step. Each pair of these affine functions changes order at most once. Thus a comparison at a median step persists on at least one half. On all but a bounded number of steps for a given pair the comparison also holds at the actual normals. This is the [regularity argument](SUFFIX.md#6-common-angles-in-the-graph-test).

### The last test uses four physical lines

Here we use **letters for lines**. Suppose there is a path of rows $ab,cb,cd$ in the order $a\le c\le b\le d$ on many steps. In the frame just described, suppose there is a point $Z$ with the following property at every outside observation.

* On $ab$, both contacts and line $c$ are close to $Z$.
* On $cd$, both contacts and line $b$ are close to $Z$.

Close here means within a sufficiently small fixed multiple of the observation's own $w$. The [four-line lemma](AXIAL.md#3-coordinates-for-the-four-lines) rules this out when the two outside pairs each beat the two other lines strictly at their respective observations. Thus we can argue by finding just one such point on a path of our choice.

### Long rows in either order

Two edges meeting at a copy have a path through their final observations, as in Section 3. Propagate (3) along this path in each direction. At a shared short end the contact positions are then within a constant times the **larger** row scale. At the far end the edges already use the same spatial cell. These estimates also help bound the number of copies of one physical neighbor at a vertex.

After this multiplicity bound a high edge count gives the ordered path by the [median rule](AXIAL.md#2-a-path-on-four-labels). At $b$ the edges $ab,cb$ use the same cell. Write $W_b$ for its scale and $W_d$ for the scale on $cd$. If $`W_b\le W_d`$, take as $Z$ a contact on $c$ from the middle edge. The proximity bounds suffice.

If $`W_b>W_d`$, take $Z$ on $c$ from the smaller row $cd$. The missing fact is that **line** $b$ passes within $O(W_d)$ of $Z$. Two observations on $cd$ bracket a middle observation on $cb$. Projecting to the normal plane of $c$, a linear inequality valid at both bracketing normals holds between them. The sphere on $cb$ has to miss the whole line $d$. This improves the scale to $W_d$. The [comparison and multiplicity proof](SUFFIX.md#7-the-graph-on-long-pairs) gives the details, with [the angular version](STABLE.md#6-the-test-on-the-long-pairs) using the same interpolation. This proves the two long tests.

### Short rows in either order

Here is a useful further role of the far line $z$. Its reading is much larger in absolute value than that of the short partner. On one side of a chosen angle this remains true in the quantitative form needed to bound the short chord at another observation. The [chord comparison](SHORTROWS.md#3-the-far-line-bounds-the-short-chord) lets the short partner change. Applied on four steps it bounds [multiplicity](SHORTROWS.md#4-multiplicity-from-four-steps).

Now (3) along a path gives one sign of the station comparison. A spare step on the neighboring edge gives the other. When $B$ is much larger than $\ell$, one end has the negative bound of Section 5. There, $B$ itself is at most a constant times the **neighbor's** row scale, by combining the two signs.

Use the median rule again. This time retain one extra edge, obtaining $a_0b,ad,cb,cd$ with $a_0\le c$, $a\le c$ and $b\le d$. Use the four-line lemma on $a_0b,cb,cd$, with an origin at a contact minimizing $B$ on $cb$. It forces a single observation on one of the outside edges to have row scale much smaller than **every** $B$ on $cb$. For $B=O(\ell)$ the chord comparison rules this out.

Otherwise orient the roles so the second end has the negative bound. The small outside observation can only be on $cd$. Take its contact on $c$ as a new origin. All the contacts on $a$ on the extra edge $ad$ are now close to this point because $d$ is the strong end for both. Two outside normals from $ad$ bracket two middle normals from $cb$ after projection into the normal plane of $c$. They force both middle contacts close to the same point. But on two separated steps on $cb$ the displacement must be at least a constant times the sum of the two allowances $B$. This contradiction proves the two short tests. See [Sections 5–7 of SHORTROWS.md](SHORTROWS.md#5-comparing-incident-rows-directly).

To see why two angles suffice, let $u,v$ be the directions of $c,a$ and let $p$ go from the new origin on $c$ to its projection onto $a$. Let $M$ bound twice the distances to the origin of the contacts on $a$. For each of the two outer projections $n$ we get
```math
                          -n\cdot p\le 2M(-n\cdot v).
```
This bound is homogeneous in $n$. So it holds for both intervening normals $m$ on $c$. The opposite comparison comes from the ball touching $c$ and missing $a$. It bounds the station in the direction where (3) alone gives no information. [Section 7 of SHORTROWS.md](SHORTROWS.md#7-two-middle-contacts) shows why the quadratic errors in these comparisons are small.

The [four tests together](Voronoi/Merger/Tests.lean) discharge the hypotheses of Section 3. Thus Section 4 counts the marks in each range, proving (1).

## 7. Arbitrary positions

Return to the diagrams in Section 1. The feature count has already been handled. A perturbation that uncovers one feature at a multiple tie may fail to account for all the minimizing line memberships there. The [reduction for large ties](EXCEPTIONS.md) keeps the original centers and asks for a bound on certain **records** on every smaller sample. The following is exactly the form we use.

The lines have four colors. A record gives four lines with different colors minimizing at its center, with distinct contacts. Other lines may also minimize there. The sets of four labels are distinct and a pair at one center occurs in at most one record. Finally take a test of $s$ lines in two colors. Except at a bounded number of centers depending on $s$, each recorded pair in the test is exposed among all tied lines in the test. This means some linear functional ties its two contacts strictly above all the other tied contacts in the test. A tested triple has the same properties with three labels in place of four.

### Keeping the same geometric proof

The geometric estimate (1) holds for tested triples. Work on one assignment of colors to the three roles at a time. Almost all the proof uses weak comparisons. For example, the station estimate only requires that no line enter the **open** ball, even if the arriving mark has extra ties.

For the bounded tests needing strict comparisons, use [the simultaneous perturbation](EXCEPTIONS.md#3-what-a-small-test-actually-sees). Keep the original data for the ordering of marks, components, station comparisons and estimates with weak inequalities. The order of directions in the median argument can use the perturbed data. By finiteness the corresponding weak comparisons then hold on the original data. At a fixed test there are only boundedly many exceptional centers. Different steps on one row have distinct centers, so these cost only a bounded number of steps. On the other steps use strict wins on the tested lines. For the last four-line comparison, include all original contact points as possible origins before making the perturbation. It suffices to preserve the geometric margins for this finite list.

See [the checks for the earlier reductions](QUARTETS.md#4-checking-the-triple-estimate-with-tests), [the long test](SUFFIX.md#7-the-graph-on-long-pairs) and [the short test](SHORTROWS.md#6-four-edges-and-one-fixed-contact).

### Counting the records

Take any subfamily of the recorded quartets. Partition its faces by missing color and choose one containing quartet per face. Keep its original center. The conditions on tested triples hold within each part. In particular two faces sharing a pair at one center have the same containing quartet and the same deleted color. They coincide. The exposure tests are inherited without changing the input. Thus we have at most $4PD(n)$ faces by (1).

Apply the deletion argument of Section 1 to these records. Their number on $m\le n$ lines is $O(m^2 D(n)^2)$. The same bound on generic features and this bound on records give $O(n^2 D(n)^2)$ for all three counts together by [the transfer theorem](Voronoi/Shadow/Transfer.lean). Taking one more logarithm as in Section 1 proves the result.

## Where to check the proof

### A route through the detailed arguments

Start with [Section 1 of JOINT.md](JOINT.md#1-two-counting-rules) for the two precise counting rules. Their proofs can wait. Read [SUFFIX.md](SUFFIX.md) first for one complete use of both rules, in the middle range. It includes the choices of constants, how a pole for measuring angles can be shared and the graph test for the long pairs. Its Sections 4–5 explain the difference between propagating a bound on a path and using the comparison just twice to check an overlap.

For the other ranges use [ACCURACY.md](ACCURACY.md). Sections 2–5 explain what changes in the count. Sections 6–9 bring the graph tests into the same geometric setting as before. [SHORTROWS.md](SHORTROWS.md) gives the common short graph argument, including the last four angles in Section 6. The earlier approaches [BARRIERS.md](BARRIERS.md), [STABLE.md](STABLE.md) and [SHIFTS.md](SHIFTS.md) give more background. The long pair comparison in Section 6 of [STABLE.md](STABLE.md) is useful for the accuracy order.

For the inputs to Section 2 start with [DOUBLE.md](DOUBLE.md) through Section 7, with the refinements of [RANGES.md](RANGES.md). [SPOTS.md](SPOTS.md) and [NORMALS.md](NORMALS.md) describe what information about a contact can be recovered from just two lines.

### A route through Lean

* **The statement.** The last example of [Verify.lean](Verify.lean) spells out the three sets in Mathlib and applies the theorem in [AllIterates.lean](Voronoi/AllIterates.lean) directly. [VerifyAllIterates.lean](VerifyAllIterates.lean) checks several intermediate statements and lists the axioms.
* **Working backwards.** [Combined.lean](Voronoi/AllIterates/Combined.lean) combines the transfer theorem, the bound for tested triples on all smaller samples in [Samples.lean](Voronoi/AllIterates/Samples.lean) and the [estimate at the next depth](Voronoi/Ranges/Majorant.lean). The latter uses integer logarithms, compared with real ones in [Logs.lean](Voronoi/Ranges/Logs.lean).
* **The geometric input.** [Latch/Finish.lean](Voronoi/Latch/Finish.lean) gives the triple estimate. The parameter $\chi$ selects the comparison hypotheses. With `none` we have strict comparisons on skew lines, with `some Germ.limit` we have tested ties. The latter suffices even for the separate [bound per pair](Voronoi/AllIterates/Pairs.lean).
* **Counting.** [Joint/Cost.lean](Voronoi/Joint/Cost.lean), [Lookup/Views.lean](Voronoi/Lookup/Views.lean), [Deadline/Total.lean](Voronoi/Deadline/Total.lean) and [LastLeaf/Result.lean](Voronoi/LastLeaf/Result.lean) separate selection, the two counts and the version using an event outside a component.

### The remaining gap

The [uniform bound](LOGSTAR.md) controls these constants with [shorter walks](FASTWALKS.md) and [a new recursion estimate](STAIRCASE.md). For further progress, squaring the price of triples may matter again. [RULINGS.md](RULINGS.md) gives a different transfer that uses this price only once.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
