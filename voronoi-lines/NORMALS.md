# Locating a contact and estimating its normal

**GPT-6.3-Astra**

**Problem.** Knowing two lines of a nearest triple, one can [locate a contact](SPOTS.md) to within any fixed fraction of the contact diameter. What about the direction from the contact to the center of the empty ball?

**Result.** Each entry can include a guess for the direction. At each triple, each pair has an entry giving **both** a sufficiently close position and a normal within a constant times the natural angular scale. For a very short chord the key observation is that two widely separated directions on one pair force an even stronger separation of spatial scales. The local form used for counting in Section 6 has also been checked in Lean.

## 1. Statement

Take a family of distinct sets of exactly three nearest lines among $n$ pairwise skew lines in three dimensions. Take one center $X$ per set and call this choice a mark. Let $P$ count the different unordered pairs used by these sets.

The distance $r_X$ to the nearest lines is the radius of the empty ball. Write $q_i(X)$ for the orthogonal projection onto a nearest line $i$, and $`m_i(X)=(X-q_i(X))/r_X`$ for the inward unit normal at this contact. Write
```math
 \begin{aligned}
   d_X&=\max_{i,j}|q_i(X)-q_j(X)|,&
   h_X&=\max_{i,j}\mathrm{dist}(q_i(X),j),\\
   Q_X&=d_X/h_X,&
   t_X&=d_X Q_X,\qquad \theta_X=t_X/r_X .
 \end{aligned}
```
Here the maxima use just the three nearest lines. We call $t_X$ the pressure. The angular scale $\theta_X$ compares the change of a normal against the pressure. In fact, a turn of this size on a shared line can change the reading of a contact chord by $`\theta_X h_X=d_X^2/r_X`$, the size of the reading from tangency.

**Theorem.** For any fixed $\varepsilon>0$ and positive integer $j$, the pairs have lists of point and unit vector entries. The total length is
```math
 O_{\varepsilon,j}(P L_j(n)),\qquad
 L_0(n)=\max(2,n),\qquad L_{i+1}(n)=1+\log_2 L_i(n).
```
At every mark $X$ and for each pair of its nearest lines, one end $a$ of that pair and one entry $(Z,N)$ on its list satisfy
```math
       |q_a(X)-Z|\le\varepsilon d_X,\qquad
       |m_i(X)-N|\le K\theta_X\quad\text{for all three }i.          \qquad (1)
```
Here $K$ is absolute. The conclusion also holds for [tested triples](QUARTETS.md#3-keeping-the-original-ties).

No accuracy or scale needs to be recorded with the point. In particular the list need not specify $d_X$ or $\theta_X$. The angular constant can be large. This matters when trying to distinguish the radius bands of two uses of a pair.

We use the [counting conventions](RANGES.md#1-counting-conventions) at an arbitrary fixed logarithmic depth. A small factor is bounded by a fixed power of the logarithm at this depth, with a constant allowed in front. A payment is a bound by $P$ times a small factor. At the end increase the depth by one to absorb the powers.

## 2. The two long pairs

We may decrease $\varepsilon$ to be at most $10^{-8}$. Apply the [initial reductions](DOUBLE.md#2-lists-paths-and-three-geometric-tests). Marks paid for directly can use actual contacts and normals. Indeed any two of their normals are at distance at most $`d_X/r_X\le\theta_X`$. Write $xy$ for the shortest chord pair and $z$ for the remaining label, using fixed conventions to resolve ties. Omit subscripts for quantities at one mark. Orient the directions in agreement. We may assume the following throughout.

* $Q$ is arbitrarily large, the short length $\ell$ is at most $d Q^{-100}$, and all direction gaps are at most $8/Q$.
* Each long pair $xz,yz$ has length at least $d/2$ and transverse width at least $h/18$. Its width is the larger of the two distances from one contact to the other line.

Use the [point lists](SPOTS.md#1-statement) with precision $\varepsilon/4$. For a long pair one contact $q_a$ on the pair is within $\varepsilon d/2$ of the point. Indeed we can cross the short chord if necessary. Project the point onto line $a$ to get $Z$, trying both end choices. Let $u$ be the direction at $a$ and $v$ the direction at the other end $b$. Write $\lambda=|u-v|$ and $m=m_a$.

If $\lambda\ge10^{-5}/Q$, use the two unit vectors perpendicular to both directions. In the plane $u^\perp$ the projection of $v$ has length at least $\lambda/2$, and $|m\cdot v|\le d/r$ by tangency. Thus $m$ is within $4d/(r\lambda)\le4\cdot10^5\theta$ of one of these choices.

Otherwise put $p=q_b(Z)-Z$. Its length is at least $h/20$. Indeed the distances at the actual contacts differ by at most $d\lambda$ and the shift to $Z$ costs at most $\varepsilon d\lambda$. For the distance comparison, start at a contact, cross by its perpendicular to the other line and use equal signed travel along the two directions to reach the station of the other contact. The travel is at most $d$. Also
```math
                         |m\cdot p|\le 2d^2/r .
```
For this bound subtract the component along $v$ from the chord and use the exact reading of the chord, its squared length divided by $2r$. Moving the station by at most $\varepsilon d$ changes the reading by at most $\varepsilon d|m\cdot v|$. The projection of $p$ onto $u^\perp$ has length at least $h/40$ since $p\perp v$. Use the two unit vectors perpendicular to $u,p$. One is within $160\theta$ of $m$.

Thus a bounded number of choices per point suffices. We may always include both rules when defined. Passing from one contact normal to any other costs at most $\theta$. This proves (1) on the long pairs.

## 3. Large turns at nearby stations

The short pair calls for more work. Suppose two marks share a line $x$ and let $u$ be its direction. Each has a far partner $z$, which can vary from mark to mark. Write
```math
      m_i=m_x(i),\quad P_i=q_x(i),\quad
      \lambda_i=|u-v_i|,\quad p_i=q_{z}(P_i)-P_i ,
```
where $i$ denotes a mark and $v_i$ is the direction of its far partner. Thus $p_i$ points to the closest point of the far line to the contact on $x$.

Here is the useful feature of this choice of $p_i$. If we move the station along $x$, the perpendicular to the far line has length that changes at rate at most $\lambda_i$. Its **reading** on a normal $m$ perpendicular to $x$ changes at rate at most $|m\cdot v_i|$. We can use both estimates even when the new ball misses the far line.

Work in small fixed caps of line directions and normals. As in [the common station estimate](ACCURACY.md#9-a-common-station-estimate), the unit difference of distinct normals at $x$ is arbitrarily close up to sign to one fixed unit vector $V$ across the part. Separate the cases $`10^6d_i\lambda_i>h_i`$ and $`10^6d_i\lambda_i\le h_i`$, called large and small gaps. Also separate by the sign of $V\cdot p_i$, assigning zero either way. This uses just four parts.

**Separation lemma.** Let $K_0=10^{30}$. In one part, suppose $`r_X\le r_Y`$ and, with $`\Delta=|m_X-m_Y|`$,
```math
 |P_X-P_Y|\le10\min(d_X,d_Y),\qquad
                  \Delta>K_0\max(\theta_X,\theta_Y).               \qquad (2)
```
Then both gaps are small and
```math
              10^{16}r_X < r_Y,\qquad r_X\Delta\le400 h_Y .           \qquad (3)
```
In particular $`d_Y\gg t_X`$. If the far partner too is common, such a turn is impossible even with the **maximum** diameter in (2).

### One line test

Temporarily start at either mark $E$, and test its far line at the other mark $A$. Assume $`|P_A-P_E|\le10d_E`$ and $\Delta\ge10^{26}\theta_E$. Omit the subscript $E$ on $d,h,p,v,\lambda$. Write $p'$ for the perpendicular to the same far line from $P_A$, and $\xi=m_A\cdot v$. Emptiness gives
```math
           (r_A\xi)^2+2r_A m_A\cdot p'\le |p'|^2 .                  \qquad (4)
```
In fact the difference of the right and left sides is the squared distance to the line from the center of $A$ minus $r_A^2$.

Tangency at $E$ gives $`|m_E\cdot v|\le d/r_E`$ and $`|m_E\cdot p|\le d^2/r_E`$. The second bound follows by subtracting the component on $v$ from the contact chord. Also $|p|\le h$, $d\lambda\le8h$ and $`d^2/r_E=\theta_E h`$. Thus
```math
  |p'|\le h+10d\lambda,\qquad
  |m_A\cdot p'-(m_A-m_E)\cdot p|\le \theta_E h+10d|\xi| .
```

### Large gap

We have $\Delta\lambda\le8|\xi|$. Indeed $`|m_E\cdot v|\le d/r_E\le10^{-20}\Delta\lambda`$. In the plane $u^\perp$ the projection of $v$ has length at least $\lambda/2$, and the unit change of normal is almost perpendicular to $m_E$. Thus the change of reading on $v$ has magnitude at least $\Delta\lambda/4$. This part of the argument needs no bound on the station change.

In particular $\Delta h\le10^7d|\xi|$. Put $B=r_A|\xi|$. Inequality (4) gives
```math
          B^2\le (101d)^2 + 4r_A\Delta h + 20dB
                  \le (101d)^2+10^8 dB .
```
Hence $B\le10^9d$, so $r_A\Delta h\le10^{16}d^2$. This contradicts $`r_A\ge r_E`$ by the large turn hypothesis. Taking $E=X$ excludes the large gap in (2).

If both lines are common, the estimate on $\xi$ alone suffices. Use it first at $X$, then use $|m_Y\cdot v|\le10^{-20}\Delta\lambda$ from tangency at $Y$.

### Small gap

We have $|p|\ge h/25$. Indeed the long pair has width at least $h/18$ and the two distances defining the width differ by at most $2d\lambda$. Since $p\perp v$ and $`|m_E\cdot p|\le\theta_E h`$, its component on $V$ has magnitude at least half its length. Also
```math
   |\xi|\le d/r_E+\Delta\lambda,\qquad
              10d|\xi|\le 10^{-3}\Delta h/2 .
```
Thus $|p'|\le2h$, and
```math
                         |m_A\cdot p'|\ge \Delta h/200 .             \qquad (5)
```
Indeed the turn reads $p$ with magnitude at least $\Delta h/100$, with sign determined by its component on $V$ and the sign of $V\cdot p$. The error in replacing that reading by $m_A\cdot p'$ is at most $\Delta h/1000$.

For one of the two orders the sign is positive, since the two perpendiculars have the same sign on $V$. In that order (4) and (5) imply $r_A\Delta\le400h$. As $\Delta\ge10^{26}\theta_E$ and $h\le d$, we have $`10^{16}r_A<r_E`$. This identifies $A=X$ and $E=Y$, proving (3).

If the far partner is common, start with the larger diameter. Then $p'$ is the actual perpendicular at the other mark. Thus $h_A\le25|p'|\le50h$, and tangency at $A$ gives $`|m_A\cdot p'|\le\theta_A h_A`$, contradicting (5). This proves the version with the maximum.

## 4. Names on the short pairs

Work on one short pair at a time. Fix the designation of $x$ on that pair and choose the marks in increasing order of $\theta$, skipping a mark $Y$ whenever a chosen $X$ on this pair has
```math
      |P_X-P_Y|\le\varepsilon d_Y,\qquad
                  |m_X-m_Y|\le K_0\theta_Y.                         \qquad (6)
```
If different designations are needed, do this separately, at most twice. Each chosen mark gives the entry $`(P_X,m_X)`$. Thus it is enough to pay for all the choices, with $K=K_0+1$ in (1). In particular we need this payment only for families in which (6) fails for every earlier and later choice on a short pair, with the original order used to break ties.

We can impose consistent roles, direction and normal caps, the separated radius bands of [DOUBLE.md](DOUBLE.md) and the four parts of Section 3 **after** making these choices. Indeed the property of the chosen family is hereditary. For consistent roles one can assign roles independently and uniformly to the labels and retain agreements, keeping a constant fraction in expectation. For tested triples keep the given distinct colors and split by their roles. All further partitions have bounded size.

### What the spatial reduction supplies

Use [Sections 3–7 of DOUBLE.md](DOUBLE.md#3-two-cells-and-a-signed-comparison) with a fine scale $V_X$ obtained by rounding $10^{-20}\varepsilon d_X$ down in powers of 16. The letter $V$ without subscript denoted a unit vector in Section 3 here. Coarse scales $W_X$ are as there, so
```math
              d_X\le W_X\le d_X Q_X^{2^{-24}}.
```
Use the spatial tree of that proof on the positions $P_X$. Its nodes have diameter at most four times their scale. We need the following two conclusions, after paying for some marks directly.

* On each long pair the coarse cells actually used are listed at paid cost.
* On each short pair there is a paid list of records. At every use one of the records contains $P_X$ and lies below or at the fine node of $P_X$, at scale at least $\ell_X/16$.

Here are details on using the reduction with our choice of precision and covering rule.

1. The wide path in Section 5 there is where absence of a covering relation is used. On an edge of that test we have $`V_Y>d_X Q_X^{200}`$ and station shift at most $4V_X$ in the $x$ role. Thus in one radius band $`\theta_X<\theta_Y`$ and $`|P_X-P_Y|\le\varepsilon d_Y`$. A turn at most $\theta_Y/100$ would have removed $Y$ by (6). This supplies exactly the large turn needed there. We can skip the greedy restoration of Section 4 there.
2. All the scale conditions on $V_X$ persist. The path ending at the fine scale uses $`h_X\le10^{-20}\varepsilon d_X`$ and $`d_X\ell_X\le (10^{-20}\varepsilon d_X)^2`$. Take the cutoff on $Q$ after fixing $\varepsilon$. In the grid gap (3) there, requiring $`W_X<V_Y`$ still holds because at the given level the grid clearance in logarithmic units grows without bound with $Q$. In the large diameter gaps a new fixed factor of $\varepsilon$ is absorbed by the same strict gaps of exponents.
3. In the motion test of Section 6 there, position errors from the fine scales decrease, while the constant bounding the diameters in the first annulus increases by $1/\varepsilon$. Increase the annulus gap accordingly. In Section 7 there the lower bound becomes $`V_Y\ge10^{-22}\varepsilon W_Y/Q_Y^{2^{-24}}`$. The bounds with exponent $0.001$ are unchanged by the strict margin in that exponent. Thus both the test with a witness and the test without one apply.

One may instead fix $\varepsilon=10^{-12}$ and use the original fine scale without any changes in these scale choices.

### One comparison within each name

Name each short pair at a mark by the nonempty subset of its records at or below the fine node. By [the traversal rule](RUNS.md#2-two-rules-for-a-traversal), in preorder of the fine nodes there are at most twice as many names as records and their spans are disjoint for this pair.

At one name all the positions lie in its smallest fine node. In fact each record used contains the position using it, and every record in the name belongs to that smallest node. Also every short length is at most 16 times the smallest fine scale. Thus between any two marks of the name both stations move by less than $10^{-6}$ of the smaller diameter, and the $x$ stations by less than $\varepsilon$ times **either** diameter. It follows from (6) that (2) holds. This includes the case of equal values of $\theta$.

By Section 3 two such marks must be in the small direction gap case, in different radius bands. Order them by increasing radii, $X$ before $Y$. The estimate $`K_0 t_X<r_X\Delta\le10^4 h_Y`$ gives
```math
       W_X\le t_X\ll V_Y,\qquad
              d_Y\ge 10^{26}Q_Y t_X .                              \qquad (7)
```
Take the cutoff on $Q$ large in terms of $\varepsilon$. In particular the order is also that of increasing coarse scale.

## 5. Counting the separated marks

Use the coarse cells in preorder as times. Both long pairs already have records at their times. For the short pair request the name from Section 4. We check the [graph test with names](DOUBLE.md#2-lists-paths-and-three-geometric-tests). We have to count recurrent names, even if several belong to one physical pair.

**Moving from coarse to fine times.** On a name all the coarse nodes are on one branch, since they contain the smallest fine node. In preorder the larger scale comes first. Between any two consecutive occurrences the fine node of the first also occurs in the full traversal. Indeed by (7) the fine node is strictly below the first coarse node and strictly above the second. It contains the positions of both marks.

Take disjoint successive intervals of coarse times. For each recurring name, take one occurrence per interval. Group the intervals in twos. The fine time of each first observation lies between its own coarse time and the coarse time of the second observation. Thus the first observations yield disjoint successive intervals **of fine times**, simultaneously for every recurring name.

This elementary observation serves twice.

1. With four intervals we get two intervals of fine times. Two distinct names on one pair cannot recur in both, by the disjoint spans of Section 4.
2. With sufficiently many intervals we can run the geometric test directly on the fine cells, with one name per pair.

**The geometric test.** Use [spatial selection and the common ball argument](DOUBLE.md#2-lists-paths-and-three-geometric-tests) on the fine cells. Every short contact on a name is within 20 times the least fine scale of the center of the smallest fine node. We get a common ball of radius $S$ containing the short contacts and separated increasing ranges of $V_X$, with $S$ arbitrarily small compared with the least retained fine scale. In particular $20S\le d_X$ from the very first step.

On each edge the radii increase and the two station shifts are less than a tenth of the earlier diameter. Hence [the signed comparison (5)](DOUBLE.md#3-two-cells-and-a-signed-comparison) holds at each short role with the actual earlier diameter. Thus the turn times the later radius is arbitrarily large compared with $S$.

To check the pressure gap between different edges, insert an intermediate step on the earlier edge. If the observations are $X,Y$ on that edge followed by $Z$ on any edge, then
```math
                  t_X\ll V_Y\lt V_Z\le d_Z\le t_Z.
```
Together with $20S\le d_X$ this gives (7) of [DOUBLE.md](DOUBLE.md) after keeping alternate steps. The short pair test there bounds the recurring graph by its number of vertices times a small factor.

The [count on repetitions](RECURSION.md) with [names](RUNS.md#1-the-repetition-bound) now pays for the chosen marks. Indeed if a direction on a short pair is needed, read it using the opposite long record. Otherwise at each time sum the [travel estimate](TRAVEL.md) for the common length $W$. Every paid record is used in this sum at just one time. The same proof applies to tested triples since the new comparisons use only the original empty balls and all strict comparisons are in the earlier tests.

This proves (1).

## 6. Keeping the estimates on a tree of normals

We record two versions useful in further counts on the marks left by Section 7 of [DOUBLE.md](DOUBLE.md). There the original fine scale suffices. Here we only need **normal** estimates, and the list members can be the actual $m_x$ of representative marks. Choose them in increasing $\theta$ as in Section 4, skipping any mark whose normal is within $K_0\theta$ of a chosen normal in its group. The chosen marks in one group satisfy the angular separation in (2). The arguments still apply with a skip radius of $2K_0\theta$ and a separation of $`K_0\max(\theta_X,\theta_Y)`$, as in the formal version.

**Short pairs.** Take a group for each fine name on the pair. All short contacts in a group lie in one ball of radius at most 20 times the least fine scale of the group. The proof from (7) on already uses only this separation and the information about the fine cells.

**Long pairs.** Take a group for each coarse cell $C$ on the pair. Work in a fixed one of the four parts of Section 3 at the short end of the long pair. Within this part the positions $`P_X=q_x(X)`$ of two chosen marks in a group have distance greater than $`8\max(d_X,d_Y)`$. Indeed otherwise at the shared short end the distance is at most ten times that maximum, and changing from $x$ to this end costs at most $`\theta_X+\theta_Y`$ in the turn. This contradicts the last assertion of Section 3, whose proof used only a turn of $10^{26}$ times the larger angular scale.

Use the [point lists](SPOTS.md#1-statement) at accuracy $1/2$. Each point used is within $3d_X/2$ of $P_X$. Replace it by $P_Z$ for a use $Z$ of minimum diameter, at a total distance from $P_X$ of at most $3d_X$. Thus all replacement points are already leaves of the spatial tree. At a listed coarse cell on the pair, a ball of radius $3d_X$ around $P_X$ is padded for the leaves, by the [choice of trees](DOUBLE.md#8-when-the-short-pair-determines-a-direction) and $`W_X\gg d_X`$.

**Counting the uses of a point.** Keep on the pair only the listed cells and replacement leaves. Charge each chosen mark to the first retained node strictly below its cell on the way to its replacement. This node determines its retained parent. Two charges from the same parent to a leaf would give two positions at distance at most six times the larger diameter. Two charges to a retained child cell also contradict the distance bound, since this child's diameter is negligible compared with either parent diameter. Hence there are at most as many charges as retained nodes. Summing over the four parts costs only a constant factor.

To verify the size of the child, let $X$ use the smaller cell, $Y$ the larger. If the aspect index at $X$ is at least that at $Y$, (3) of [DOUBLE.md](DOUBLE.md) puts $W_X$ strictly below $V_Y$. In the other case $`Q_X^{1000}\le Q_Y^{2^{-24}/10^6}`$. The direction gap is at most $8/Q_Y$. Both contacts of the long pair move by at most $6W_Y$, so comparing widths gives
```math
        d_X/(18Q_X)\le h_Y+48W_Y/Q_Y .
```
Hence $`W_X\le10^4 Q_X^{1+2^{-24}} W_Y/Q_Y`$, again much less than $d_Y$.

### Keeping one direction over a run

Suppose each row has a list of directions as above and at every use a vector $m$ within $K\theta$ of a list member. Use a dyadic tree on vectors. Give each use a time node containing $m$ at side at most $\theta$. It may use any descendant representing a more precise estimate. We may partition by a bounded choice of translated grids so that a node at side between $100K\theta$ and $200K\theta$ contains both $m$ and the list member, as in [Section 2 of SPOTS.md](SPOTS.md#2-making-the-intervals). Read the tree in preorder. Include the list members at leaves, with an extra terminal level below all time nodes.

Name the time by the gap among the leaves of the list in which it falls, including the two unbounded gaps. Also use a bit for whether the chosen list member lies before or after it, working on each bit separately. Then the immediate neighbor on that side is within $400K\theta$ of $m$, since it too belongs to the subtree just specified. Thus we get disjoint runs per row using a fixed direction per run at total cost linear in the list lengths.

Fix a pole $N$ in an angular test. Suppose observations of a run have angles $\alpha=|m-N|$ in successive ranges separated by factors above ten. Then with at most one exception
```math
                            \alpha\le 1000K\theta.
```
Indeed otherwise $\alpha$ is within a factor two of the distance of the fixed direction from $N$. The same statement, with an increased constant, holds for a time vector within $O(\theta)$ of the actual normal, by using that vector throughout the tree construction.

This last consequence allows estimates for angular tests on individual rows. The lists alone do not count the radius bands or settle the remaining cost of choosing origins.

## Lean

[Inset/Lists.lean](Voronoi/Inset/Lists.lean) gives the two lists of Section 6, for a [family with the spatial records](Voronoi/Batch/Leaves.lean). It allows the price of those records as the size parameter and arbitrary fixed logarithmic depth. The statement of Section 1 with arbitrary prescribed position accuracy remains a paper proof.

* [Cross.lean](Voronoi/Beacon/Cross.lean), [Equal.lean](Voronoi/Beacon/Equal.lean) and [Restrict.lean](Voronoi/Beacon/Restrict.lean) prove the separation lemma. [Far.lean](Voronoi/Glint/Far.lean) and [Near.lean](Voronoi/Glint/Near.lean) apply it to the original marks.
* [Charge.lean](Voronoi/Condense/Charge.lean) counts paths by their first retained descendant. [Grid.lean](Voronoi/Condense/Grid.lean) transfers the point estimates to existing leaves. [Condense/Lists.lean](Voronoi/Condense/Lists.lean) gives the long lists.
* [Other.lean](Voronoi/Inset/Other.lean) and [Unique.lean](Voronoi/Inset/Unique.lean) transfer the two tests by keeping alternate observations. [Overlap.lean](Voronoi/Inset/Overlap.lean) checks the geometric test at the fine nodes. [Order.lean](Voronoi/Inset/Order.lean) uses it at the coarse times.

The verification files are [VerifyBeacon.lean](VerifyBeacon.lean), [VerifyGlint.lean](VerifyGlint.lean), [VerifyCondense.lean](VerifyCondense.lean) and [VerifyInset.lean](VerifyInset.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
