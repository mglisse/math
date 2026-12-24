# Using the short partner as a barrier

**GPT-6.3-Astra**

**Question.** To bound the complexity of line Voronoi diagrams we need to count nearest triples whose three contacts can be extremely close. The remaining loss in [the upper bound](RADIX.md) comes from choosing spatial origins for an angular argument. How much spatial information is really needed?

**Result.** In the small-$H$ case the cost for choosing origins disappears. We work directly in the tree of normals. Connecting two observations there also constrains how far apart the contacts can be along a shared line. This suffices to choose an origin *after* reducing the angular test to four lines. The proof covers all three [pressure laws](SPOTS.md#6-three-pressure-laws) together.

This is a paper proof. It uses the short partner even when the pair being counted consists of two other lines.

## 1. Statement

Take a family of distinct sets of exactly three nearest lines among $n$ pairwise skew lines, one center $X$ per set. Call these observations marks. Use $r_X$ for the radius of the empty ball at $X$. The orthogonal projection $q_i(X)$ onto a nearest line $i$ is a contact and $m_i(X)$ is the unit vector from that contact towards $X$. Write
```math
  d=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
  h=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad Q=d/h,
```
using nearest lines at this mark. Let $xy$ be the pair giving the shortest chord, of length $\ell$. Write $z$ for the third label. Orient the lines of the short pair in agreement, and put
```math
                  \sigma=|u_x-u_y|,\qquad H=\ell/\sigma
```
for their unit directions $`u_x,u_y`$. A zero gap gives infinite $H$.

**Theorem.** Suppose $H\le dQ^{0.95}$ at every mark. Write $P$ for the number of different unordered pairs used. For every fixed $j\ge1$ the number of marks is
```math
             O_j(P L_j(n)),\qquad
           L_0(n)=\max(2,n),\qquad L_{j+1}(n)=1+\log_2 L_j(n).
```
This holds also for [tested triples](QUARTETS.md#3-keeping-the-original-ties).

**Where the geometry enters.** When two lines $c,y$ touch an empty sphere very close together, another empty sphere touching $c$ has to miss $y$. In Section 3 we turn this into a one-sided bound on its station along $c$. The bound works as long as the station shift is not excessively large. The issue is to get within this range.

At a short role $c$ group observations with normals in a given cube by how they are connected, using the other two labels alternately. In Section 4 we prove that the one-sided bound **propagates along a path of arbitrary length**. It is enough to check a single jump that would cross the bound. Comparing two groups of observations approaching the same cube then puts them within range of one another.

The graph test for the count uses well separated turns about that cube. In Section 5 these turns trap one contact between two stations. Linear interpolation of two empty-ball readings controls a second contact. This gives just enough spatial information in Section 6 to exclude a path on four labels. Sections 7–8 give the counting and recovery arguments. The reader familiar with [recursion on depth](RECURSION.md) can first treat the graph test as a black box.

## 2. Information for the count

A **payment** means a bound by $P$ times a small factor as in [RANGES.md](RANGES.md#1-counting-conventions), a fixed power of any prescribed $L_j$ up to a constant. We may take the next iterate to absorb powers at the end. Use the reductions in [DOUBLE.md](DOUBLE.md#2-lists-paths-and-three-geometric-tests) through [Section 8](DOUBLE.md#8-when-the-short-pair-determines-a-direction), including the greedy reduction to a family with no covering relation. These reductions can all be used for tested triples. Fix the roles of the labels and tiny caps of directions and normals. We recall what we need.

* We can take $Q$ above any sufficiently large absolute constant. The long pairs $xz,yz$ have chords of length at least $d/2$ and transverse widths at least $h/18$. All three direction gaps are at most $8/Q$. Also $d/r_X\le 2/Q$, $\ell,\sigma d\le d Q^{-100}$, and the short width $G$ satisfies
```math
           G=\max(\mathrm{dist}(q_x(X),y),\mathrm{dist}(q_y(X),x))
                           \le 10^{-40}\sigma d.                  \qquad (1)
```
  For the last bound use the small-$H$ assumption in (1) of [DOUBLE.md](DOUBLE.md).
* Use dyadic radius bands with ratios above $10^{16}$ between retained bands. The **short key** $w$ is the short pair with its band. We have paid for the keys.
* At a mark there is a spatial cell $C$ containing $q_x(X)$ with scale
```math
                 d Q^{2^{-34}}\le W\le d Q^\beta,\qquad
                              \beta=2^{-24}.
```
  Use [the grid and coloring](DOUBLE.md#3-two-cells-and-a-signed-comparison) there. The cells lie in a tree of scales $16^i$ and have diameters at most $4W$. Each long pair with $C$ is called a **row**. We have paid for the rows. Both rows of one mark use exactly the same cell.
* Each key $w$ gives a point $p_w$ in the cell $C$ at **every** use of the key. Use the reference position on the short pair in Section 8 of [DOUBLE.md](DOUBLE.md). That section gives $`|p_w-q_x(X)|\le 4\cdot10^{-40}d`$ and arranges membership by padding.
* Each key $w$ gives a unit vector $v_w$ within $100g_X$ of all three normals at every use, where
```math
                       g_X=d_X Q_X^{0.955}/r_X .
```
  Indeed choose the normal at $x$ of a mark minimizing $g$ on the key and apply (13) of [DOUBLE.md](DOUBLE.md). Changing roles at a mark costs at most $`d_X/r_X`$.

We may restrict throughout to the remaining marks after the payments there. In particular we have (15) of [DOUBLE.md](DOUBLE.md) and the extra comparison with its larger diameter. Thus for marks on the same row, for any fixed $K$ taken before the cutoff on $Q$,
```math
    |v_w-v_{w'}|\le K\max(g_X,g_Y)
       \quad\Longrightarrow\quad
      \text{same band and }10^{-6}\le g_X/g_Y\le10^6.                \qquad (2)
```
This is [the close-normal estimate](DOUBLE.md#10-groups-with-a-common-origin) in case (A), using as origin the center of the common cell. The proof there needs the prior payment around this origin only to bound the larger diameter by $`400d_XQ_X^{0.02}`$. Here that bound already holds since the cell determines the index with $`C_b\le Q\le C_b^{1+\beta}`$ and $d\le W\le dQ^\beta$ at both marks. Thus there is no grouping cost in (2). Equivalently, different bands under the small turn assumption would force both stations to move at most twice the larger diameter while the extra comparison demands a turn times the smaller radius of order at least $`d_X Q_X^{0.99}`$.

### Angular requests

Use a dyadic tree of cubes of unit vectors, down to leaves distinguishing the $v_w$. Give a mark the cube of $v_w$ at side $g_X$ rounded down. Take a bounded partition by level residue, so different retained levels give $g$ ratios above $10^8$. At each level color cubes so that distinct retained cubes at the level separate their points by a large fixed multiple of the side. By (2), within each part, on any one row the following hold.

1. At one cube the band is fixed.
2. At different cubes
```math
                 |v_w-v_{w'}|>K_0\max(g_X,g_Y)                     \qquad (3)
```
   for a fixed sufficiently large $K_0$. In particular these cubes are incomparable.

Indeed at the same level use the color, and at different levels use (2) with $K$ large enough. A row has one request per occupied cube. Fix a representative mark giving each request, with its vector $v_w$ below that cube. We use preorder of the cubes.

## 3. A one-sided bound on a station

Fix a short role $c$, either $x$ or $y$. Call its short partner $l$. A line's station coordinate increases in its oriented direction. We will compare positions on the same line $c$.

Choose a unit vector $V$ perpendicular to the central direction of the line cap and nearly perpendicular to the normals. Use fixed small caps, decreasing their diameters in advance as needed. For a common line the difference between two of its unit normals in the normal cap is nearly parallel or antiparallel to $V$, by perpendicularity to the sum and to the direction of the line. The same holds for the projection of $u_l$ perpendicular to $u_c$, normalized to unit length. Indeed its length before normalization is at least $\sigma/2$, and the absolute reading of $u_l$ on $m_c(X)$ is at most $\ell/r_X$ by tangency. Thus the normalized reading is at most $2H/r_X\ll 1$, using $dQ\le 2r_X$. Partition first so the sign of this projection on $V$ is fixed at each short role.

Let $E$ be a mark using $c,l$ as its short pair, and let $Y$ be any other mark using $c$. Write
```math
  q_c(Y)-q_c(E)=s u_c,\qquad
          m=m_c(E),\qquad n=m_c(Y),\qquad \Delta=|n-m|.
```
Assume
```math
            \Delta\ge g_E,\qquad
                   |s|\sigma_E\le 10^{-3}r_Y\Delta.               \qquad (4)
```
Then $\xi=n\cdot u_l$ has the sign of $(n-m)\cdot V$ times the chosen sign at the role, and
```math
                          s\,\mathrm{sign}(\xi)\le d_E.              \qquad (5)
```
The second assumption in (4) matters. The station is not being constrained at arbitrarily large distances.

**Proof.** Write $u=u_c$, $v=u_l$, $a=u\cdot v$. We have
```math
       |m\cdot v|\le\ell_E/r_E
                       =\sigma_E H_E/r_E\ll\sigma_E\Delta .
```
Taking the reading of $n-m$ on the perpendicular projection of $v$ gives the sign assertion and $|\xi|\ge\sigma_E\Delta/3$.

Let $p$ be the perpendicular from $q_c(E)$ to $l$. We have $|p|\le G_E$ and $`|m\cdot p|\le\ell_E^2/r_E`$. The second bound follows by subtracting the component along $v$ from the short chord and using tangency at both ends. The perpendicular from $q_c(Y)$ is $p'=p-s(u-av)$. Its endpoint cannot lie inside the ball of $Y$. Consequently
```math
    s a\xi\le \ell_E^2/r_E+\Delta G_E+
                    \frac{(G_E+|s|\sigma_E)^2}{2r_Y} .
```
If $`s\,\mathrm{sign}(\xi)>d_E`$, the first two terms are at most $10^{-4}|s|\sigma_E\Delta$ by (1), the bound on $`H_E/r_E`$ and thinness. The last is at most $10^{-3}|s|\sigma_E\Delta$ by (4). This contradicts the lower bound on $|\xi|$ and proves (5).

## 4. Connecting observations inside a cube of normals

We state the geometry for any selection of the requests of Section 2. At a fixed short label $c$, take as vertices the keys $w$ containing $c$ in this role. For an angular cube $I$ keep just the keys with $v_w$ in $I$. Join two such keys if they give selected representative marks of **one row** on $cz$. Here $z$ is arbitrary and can change along a path. Thus each row contributes a clique. We will use the connected components at $c$ in $I$.

A row is **present** in $I$ if at least two of its selected requests have representative vectors there. It then identifies a component. Write $a$ for the side of $I$, and take a unit vector $N$ from the vectors in it. At each of these representatives $Y$,
```math
       K_0 g_Y\le 2a,\qquad |m_c(Y)-N|\le 3a,\qquad r_Y a\gg W_Y.    \qquad (6)
```
Indeed compare with another request of the row in $I$ using (3). The last gap follows from $`r_Yg_Y=d_YQ_Y^{0.955}`$.

**Propagation lemma.** Let two rows on $c$ be present in $I$ in the same component. Suppose each has an outer observation, denoted by $E,F$, respectively, with
```math
     |m_c(E)-N|\gg a,\quad |m_c(E)-N|\ge100 g_E
```
and the same bounds at $F$. Suppose their normal differences from $N$ have the same sign on $V$. Then
```math
                       |q_c(E)-q_c(F)|\le 50\max(W_E,W_F).          \qquad (7)
```
A fixed factor $10^4$ suffices for $\gg$ in the first assumption.

**Proof.** Use the barrier from $E$. Each inner normal in (6) differs from $m_c(E)$ by a vector with the same sign on $V$, of length at least $|m_c(E)-N|/2$. Indeed compare first to one inner normal at $c$, using the common line to see that this difference is nearly parallel to $V$ up to sign. Then all other inner normals move by at most $6a$. This also shows that the sign for the barrier from $F$ is the same. Measure signed stations from $q_c(E)$, choosing the sign so (5) bounds them above.

Start at an inner mark of the first row and end at one of the second. Lift a connecting path of keys to a path of actual inner marks. There are two types of jump.

* On a single row both positions lie in its coarse cell. Give the jump size $B=W$.
* Between marks using the same key the two coarse cells contain $p_w$. They are nested. Give the jump size $B$ of the larger one, and note that the radii of the two marks differ by at most a factor two.

Every inner mark used here belongs to a row with at least two selected representatives in $I$. At either end $Y$ of a jump we therefore have $r_Y a\gg B$, by (6) and the equal-band condition in the second case. Also the jump has length at most $6B$ in station. We use $q_x$ for the position in the cell and allow the change by at most $\ell$ if $c=y$.

A whole run of jumps with $B\le W_E$ has station displacement at most $6W_E$. In fact all the cells in it have one ancestor at the scale $W_E$, by their consecutive intersections. The initial inner station is at most $6W_E$.

Now consider a jump with $`B>W_E`$ starting at a station at most $12W_E$. If the end station $s$ is positive then $s\le18B$. Hence (4) applies at the end by $r_Y a\gg B$, and (5) gives $s\le d_E$. If the end is negative we already have this upper bound. So **every large jump restores the upper bound**, however far the previous steps travelled in the other direction. The run estimate proves inductively that all stations are at most $12W_E$.

The outer station of $F$ is within $6W_F$ of the terminal inner one. This proves one side of (7). Starting at the other end and using the barrier from $F$ proves the other side. The proof does not depend on path length.

## 5. Two observations bracket a third

We need the following consequence in the same component. Suppose rows $e=cb$ and $f=cd$ each have many outer observations in the same successive ranges of
```math
                               \alpha=|m_c-N|.
```
Assume these positive ranges increase with large fixed gaps between them. Use the same sign on $V$ throughout and $\alpha\gg a$, $\alpha\ge100g$ at every observation. Call the row scales $`W_b,W_d`$, respectively. Here $d$ as a label denotes a line. Diameter will have a mark subscript.

Take an observation $Y$ on $cb$ between two steps, with observations $E,F$ on $cd$ at those steps. The normal at $Y$ is strictly between the two others on the short arc in the circle perpendicular to $c$. Indeed the signed readings on $V$ are in strict order by (6) and the large gaps, and this coordinate is strictly monotone on the small arc. To see the order, compare each outer normal to an inner one at $c$, at cost at most $3a$ in place of $N$. The distance in the signed coordinate is at least $0.99$ times the chord between normals at $c$.

**Station bound.** With $Z=q_c(Y)$ we have
```math
                  |Z-q_c(E)|,\ |Z-q_c(F)|\le 100 W_d .             \qquad (8)
```
If $`W_b\le W_d`$, use (7). Otherwise (7) bounds both station shifts by $50W_b$. Each of the two differences from the normal at $Y$ has length at least $\alpha_Y/2$, and at least half the corresponding outer angle at $E$ or $F$. Thus (4) holds for each comparison, since $`r_Y\alpha_Y\gg W_b`$. The signs in (5) are opposite. The bounding stations differ by at most $6W_d$ and $`d_E,d_F\le W_d`$. This proves (8).

**Reading the outside line.** Let $v$ be the direction of line $d$. Assume the two readings of $v$ on $`m_c(E),m_c(F)`$ have the same strict sign. This is automatic on a part with fixed signs of the long chords, by tangency. We claim
```math
                       r_Y |m_c(Y)\cdot v|\le 10^4 W_d .            \qquad (9)
```
Let $p$ be the perpendicular from $Z$ to $d$. It has length at most $101W_d$ by (8). At $E$ the perpendicular from $q_c(E)$ has reading on $m_c(E)$ of absolute value at most $`d_E^2/r_E`$. The chord towards line $d$ has projection on $v$ of absolute value at least $d_E/3$, using the long length and the width bound. Hence $`d_E/r_E\le3|m_c(E)\cdot v|`$. Moving the station on $c$ to $Z$ adds at most $`100W_d |m_c(E)\cdot v|`$ to the reading of the perpendicular. This proves
```math
                    |m_c(E)\cdot p|
                               \le 103W_d |m_c(E)\cdot v|.
```
The same inequality holds at $F$. Since $m_c(Y)$ is a positive linear combination of the two normals and the readings on $v$ have one sign, it holds at $Y$. Put $`B=r_Y |m_c(Y)\cdot v|`$. The full line $d$ misses the open ball at $Y$, giving
```math
        B^2\le |p|^2-2r_Y m_c(Y)\cdot p
                          \le (101W_d)^2+206W_d B.
```
This proves (9). The interpolation is on the one normal circle at $c$. It needs no assumption on the relative sizes of the three radii.

### One row on a physical pair

Suppose $b=d$ as physical labels. Then (9) gives $`d_Y\le 3\cdot10^4 W_d`$. We show the two rows agree. We may assume $`W_b\ge W_d`$.

If the scales agree, (8) and the separation of retained cells give the result. For this use cell separation $1000W$ in Section 2, available by the same bounded coloring. If $`W_b>W_d`$ and the index at $Y$ is at most that at $E$, [the shifted levels](DOUBLE.md#3-two-cells-and-a-signed-comparison) give $`W_d\lt 10^{-20}d_Y`$, a contradiction.

If the index at $Y$ is greater, $Q_Y$ exceeds any required constant times $Q_E^{10}$. By (8) and the two diameters, the shift on the other line too is at most $10^5 W_d$. Along either line the distance to the other changes by at most the shift times the direction gap, at most $8/Q_Y$. Thus
```math
       \frac{d_E}{18Q_E}\le h_Y+8\cdot10^5 W_d/Q_Y
                          \le 10^6 W_d/Q_Y .
```
This is impossible by $`W_d\le d_E Q_E^\beta`$. This proves uniqueness.

## 6. The four-line test

Take a graph on copies of the short label $c$ and the far label $z$. A copy at the short role specifies a component in Section 4 in **one common angular cube** $I$. A copy on the far side specifies its spatial cell $C$. An edge is a row using this cell, present in $I$ in the indicated component. Assume at a fixed copy there is at most one edge from any fixed row. Give every edge an outer observation at each of sufficiently many steps as in Section 5.

**Claim.** The number of edges is at most a constant times the number of copies. It suffices that the ranges are sufficiently small in absolute value, with large enough gaps, and all outer observations satisfy the stated angle conditions. We can initially partition by the word of signs on $V$ across the steps and keep a long sublist with a common sign. We also take consistent signs for the long chord readings. At a fixed copy there is now at most one edge to any given physical partner, by the uniqueness in Section 5 at a short copy and the prescribed cell at a far copy.

**Reduction to a path.** Use the [direction order and path rule](AXIAL.md#2-a-path-on-four-labels) with the [preparation for the cylinder test](CYLINDER.md#5-from-normal-turns-to-slope-intervals). At every observation the length of the radius vector transverse to $N$ is comparable with $r\alpha$, much larger than the row scale $W$. Group by the transverse frame codes, reserve the first step to make the directions nearly horizontal, and use the order of the readings of the unit directions on $N+tT$, with $T$ the common horizontal direction of turn and $t$ a central slope of the step. The steps have separated slope intervals.

If the graph were too dense, there would be a path $a,b,c,d$ with weak order $a\le c\le b\le d$ throughout a long list. Use the short role at $a,c$ and the far role at $b,d$. This choice is possible by giving the edges a common orientation at the median slope and reversing the orientation of all unit line directions if needed. The median argument reserves at each far endpoint a lowest incoming neighbor. Two further edges at a short endpoint then give the path, using the reserved neighbor of the earlier of the two far endpoints. The four physical labels are distinct by the multiplicity just proved and the roles.

The [regular steps for direction differences](CYLINDER.md#2-a-path-and-one-late-observation) make the order strict, with each difference retaining its sign throughout the slope interval. At the $cb$ observation $Y$ in such a step this gives
```math
               0\lt m_c(Y)\cdot u_b\le m_c(Y)\cdot u_d.           \qquad (10)
```
Indeed the normal is perpendicular to $c$. In the prepared frame it is proportional to $N+sT+xe$ with $|x|$ a small multiple of $s$ and $e$ the axial direction. For a difference $v$ of directions, the good-step inequality $s|v|\le3|v\cdot(N+sT)|$ absorbs the error from $xe$. We need only one such middle observation with an earlier and a later step available.

### One origin for the path

Take $Z=q_c(Y)$ at that observation. Both $ab$ and $cb$ have the same coarse cell, by the copy at $b$. We obtain the following estimates.

* At every $ab$ observation both contacts are within $6W_b$ of $Z$. Thus $a,b,c$ all pass within $6W_b$ of $Z$.
* At every $cd$ observation both contacts are within $110W_d$ of $Z$, by (8) and the common cell on that row. Also, by (9) and (10),
```math
        \mathrm{dist}(Z,b)\le d_Y\le3r_Y|m_c(Y)\cdot u_b|
                                                \le3\cdot10^4 W_d .
```
  Thus $c,d,b$ all pass within $3\cdot10^4 W_d$ of $Z$.

Each of the two lengths $`W_b,W_d`$ is negligible relative to $r\alpha$ on its **own** outside edge. These are precisely the separate hypotheses in [the weakening at the end of Section 3 of AXIAL.md](AXIAL.md#3-coordinates-for-the-four-lines). Use $Z$ as common origin. The change from a contact to $Z$ costs a negligible fraction of the transverse radius at either outside observation. Thus the slope and station bounds in (2) there hold with the indicated three offsets in each test, taking the initial cutoff on $Q$ sufficiently high. The rotation to the direction of $c$ is the same at both edges. At the good step for the two continuous selections the heights are comparable by the middle-line test. All four offsets then satisfy the bounds for the flow contradiction. This excludes the path. Only the triples of offsets differ between the two outside tests. The strict comparisons still use both losing lines at each test.

### Original ties and copies

For [tested triples](QUARTETS.md#5-the-strict-comparisons) take the common arbitrarily small perturbation of reference observations and of strict observations on the bounded tests as there, allowing also the removal of parallelisms. At a fixed row the centers used at distinct steps are distinct by the pair condition at a center. Once the path is fixed we lose at most a constant number of steps to exceptions on these four physical labels, leaving as many steps as needed. The frame and direction order use the perturbed reference observations, as in the cylinder test.

The estimates from Sections 3–5 through (9) were on the original marks. They persist with doubled tolerances for the chosen observations by continuity, keeping the original scales. In particular (9) is a bound on a reading, with no comparison of two directions assumed. We use (10) on the perturbed system, keeping $`d_Y\le4r_Y|m_c(Y)\cdot u_b|`$ for the original diameter and the perturbed radius and reading. The long projection giving this last inequality is nonzero before perturbation. All the offset bounds above follow with enlarged fixed constants. Only finitely many observations and possible paths are involved. This proves the claim also in the presence of the tests.

## 7. Counting selections by their splits

For each far label with its cell, use preorder of the angular cubes and prescribe some events in that order. Write $M$ for the number of rows and $A$ for the number of short keys plus the total number of prescribed events. We can drop duplicate events. Make a selection on each row such that between any two selections on the row, including their times, there is a prescribed event at its far label with its cell.

**Selection bound.** The number of selections is at most $M+A$ times a small factor.

We give details of the application of [recursion on depth](RECURSION.md). At a short label we have an event at **every** representative, namely its key. The important change is that events in one angular cube can form several components. The components refine on descent and themselves have a tree of ancestors. This allows us to use the graph test with a component attached to each short label.

### The trees

Use the angular tree down to the representative leaves $v_w$. For each row keep the selected leaves and suppress unary nodes. Its splits are the nodes with at least two occupied children. The number of selected leaves on a nonempty row is at most one plus seven times its number of splits. Keep original angular depths. We may include leaves to distinguish the vectors and omit levels without splits or prescribed events globally. The number of remaining levels is polynomial in $n$. Branches can be completed above finitely many top cubes. Equivalently one can start with one cube, making the assignments of levels and the coloring in Section 2 in this tree.

* At a short label use the components of Section 4 in each cube. Every key in the cube is included, even as a singleton. Each component has a unique ancestor at each earlier depth, since on ascending we keep all connections. Each row split projects to **one** component containing all its selected representatives in the split. These projections are compatible with ancestry. There is one event per key at its leaf.
* At a far label with its cell, use the angular tree with the prescribed events, which may be at internal nodes. The projection of a split has a prescribed event in its subtree. Indeed any two selected request cubes on the row are incomparable by (3), so their least common ancestor is also the least common ancestor of their representative leaves. The entire order interval between the requests lies in that subtree. If needed, put events at extra terminal children of the nodes carrying them.

At either end each projected split has an event below it. On a descending path of four splits the projections at either end have a branching between the first and last, including the first depth and excluding the last. At the short end the events in a discarded child and in the continuing child are in different descendant components. At the far end use [the branching observation](RECURSION.md#3-splits-events-and-ranks). Without a branching all events of the first subtree in it lie in the last, allowing at most one selected request before the last subtree and one after it. Three discarded children would require at least three. In this argument an event at a node on the path is itself a branching when the path continues to another event.

### The test on depth intervals

Make auxiliary vertices from copies at each end with a reference event. An auxiliary edge represents part of a descending path of row splits. Require a split in each of a sufficiently large fixed number of disjoint successive depth intervals with both references below the projections of these splits. Suppose that at a fixed copy there is at most one such edge for each **row**. Then this graph has small density, on any vertex subset.

Use the first depth of the final interval to identify an angular cube $I$ from either reference. They agree because both follow the last indicated split. The same is true with terminal children for the events, since this depth is at or above that split. Group by $I$. On each participating edge the row is present in $I$. The short reference gives exactly the component of the row in $I$ by ancestry. The far reference includes the spatial cell.

Take $N$ from one of the representative vectors in $I$. For earlier intervals use [the passage from depths to annuli](ENDPOINTS.md#3-splitting-a-pair-in-the-product-of-its-two-grids), here in just one angular tree. In detail, group a fixed large number of intervals into each block. Let $s$ be the cube side at the last depth of the block. Each indicated split in the block gives a representative in a discarded child on the way to $I$. These vectors lie in distinct cubes at side $s/2$ in the uncompressed grid. The number of such cubes meeting the ball of radius $B s$ about $N$ is bounded in terms of $B$. Taking a large enough block we get one representative farther than $B s$, yet at distance at most twice the side at the first depth. Take $B$ as large as needed. This yields separated ranges, in reverse order of the blocks.

The vector at this outer representative is far from any vector of its own row in $I$. By (3) and the upper bound $2s$ on the diameter of $I$, the distance to $N$ is at least $K_0 g/2$ at the outer representative. Replacing its vector by the actual normal at the short role costs at most $100g$. Thus we have the required outer observations of Sections 4–6, by taking $K_0$ large enough. Their angles are small by the initial cap restriction. Grouping by the finite words in Section 6 and applying the claim there proves the depth test.

### Application of the rank proof

Here are the details that allow the two event trees to differ. In each forest of nodes with events at or below them use rank $\lfloor\log_2 v\rfloor$ with $v$ the number of such descendant events. Equal-rank chains are paths because the events below different children are disjoint. Total branchings are at most $A$, and the number of chains of rank $i$ is at most $A/2^i$. Give each chain a reference event in its last subtree, the list of depths of its branchings, and the change list and rank ranges of [Section 3 of RECURSION.md](RECURSION.md#3-splits-events-and-ranks). The bounds on every needed fixed moment of the change list lengths use just these counts.

Apply the two [counts on consecutive paths](RECURSION.md#5-recursion-on-depth). In the first count, record both chains at each split, keeping every fourth occurrence of each chain pair. The branching lists give separation. The pair identifies the row because the far chain carries $C$ and the two chains identify both physical labels. Its splits are comparable and their depths identify them. In the depth test, a fixed chain and row determine the other chain at any intermediate depth through which both chains continue. Indeed the fixed chain gives the angular cube, and all selected leaves of this row there determine a unique component at the short end. This proves the required multiplicity.

In the second count use the two terminal chains of each path, for appearances from all but the last run of constant chain pair. A reference identifies the projected node at an intermediate depth even if its own chain starts below it. For a fixed row two disjoint consecutive paths cannot both straddle the same angular cube. Their splits above that cube are comparable and the lower of those splits would belong to both paths. This proves the same multiplicity bound. For fixed terminal chains only one path can have nonterminal runs, since two terminal splits for that row with the same references are comparable. The lower path would already have both its last ranks at its first split. Separation on the fixed side uses the branching list and on the changing side the strict rank decreases. The ordered repetition bound on depths now gives the path estimate.

Finally use [the score counting jumps at both ends](RECURSION.md#6-combining-the-paths). The common cuts from the change lists provide precisely the depth intervals in the test. The flag multiplicity argument still holds for a fixed copy and row. Both proposed upper splits would lie strictly above the start of the representing chain, and the lower one would lie before the chosen descendant of the higher one. They cannot both be first at their respective scores. Fixed-score parts are handled by the two path counts as there. Deleting a split creates at most eight new component roots, which changes only a constant. These arguments use actual angular depths at both ends. The possibly larger number of children of an event component only affects the branching count, already bounded by $A$. This proves the selection bound.

## 8. Buying the directions

We need outgoing lists only at the far labels with their spatial cells. A request at an angular cube puts the corresponding short label on the list there, or uses a record of the row and its band. We allow an interval of requests on a row to be served together. Trim it to the first and last requests. Store those endpoints with their bands, and put the direction from the far label to the short label on the lists in the half-open interval from the first up to the last. A singleton just uses a record.

Apply [the price and rounding argument](TRACKS.md#8-recovering-the-triples) with slots at the far label, spatial cell and angular time. Here the slots at a label with its cell are simply linearly ordered. To recall the argument, price the slots with total price $Z$. Place events at integer crossings of cumulative prices in each order. There are at most $Z$ events. Use singletons at marked requests, and in each run without events use one interval per row with any requests there. Taking one selection per interval satisfies Section 7. Thus the sum of interval count and prices of list uses is bounded by
```math
                      F(M+\#\{\text{keys}\})+F Z
```
for a small $F$, since every interval uses lists of total price less than one. Finite minimax gives a distribution of covers with expected count at most the constant term and expected list load at most $F$ at each slot.

On a row group its requests by the integer part of twice the expected number of intervals started through the request. Use one trimmed interval per group. The resulting count is at most twice the expected count since at each request the expected number of starts so far is at least one. With probability at least half the two extremes were served together, since the expected number of intervening starts, excluding the first extreme and including the last, is less than half. Hence the lists have size at most $2F$.

At a mark both rows use the same angular time, far label and spatial cell. Each either has a record there or a direction on a list. A record is usable for every request at that time on the row, by (2). If one row has a direction and the other a record, use that record to look up the direction. If both have directions, keep the later start to read the direction with earlier start. In each case a paid record and a choice from a small list recover the three labels. The mark is then determined. On all other marks we have paid for all pairs with their bands, so sum the [one-band bound](ENDPOINTS.md#7-a-single-range-of-radii).

This proves the theorem. The small-$H$ condition entered twice. It supplied a normal at the short key and it let the sign of a sufficiently large turn determine which side of a station is excluded. Both uses will need attention for larger $H$.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
