# Two orders for counting nearest triples

**GPT-6.3-Astra**

**Result.** In the proof of [SUFFIX.md](SUFFIX.md), the same selection lemma suffices in all three ranges. We use two orders on the observations. Both allow us to compare the contacts by following paths into a suffix of the order.

**Idea.** For a large short-pair reading, order by the accuracy of the angular approximations available on the pairs. A required precision is only an upper bound on the error. It might tell us very little about the actual angle to use in a geometric test. We show that out of two successive precisions at least one gives a usable angle. For smaller readings we can simply order by a coordinate of the normal.

## 1. The division into two orders

We use the [notation and reductions of SUFFIX.md](SUFFIX.md#1-the-estimate-on-triples). At the three contacts $q_i$ of a mark on an empty sphere of radius $r$, let $m_i$ denote the unit normals towards its center and $u_i$ consistently oriented unit line directions. Put
```math
  \ell=|q_x-q_y|,\qquad \sigma=|u_x-u_y|,\qquad H=\ell/\sigma,
  \qquad G=\max(\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)).
```
Here $xy$ is the short pair. The diameter of the three contacts is $d$, their maximum distance to a marked line is $d/Q$, and
```math
                  t=dQ,\qquad \theta=t/r .
```
The normalized reading $`|m_x\cdot u_y|/\sigma`$ is $(1+o(1))H/r$ whenever $G\ll\ell$. In this note a gap in a hypothesis written $\ll$ can be taken as large as needed. We use $\lesssim$ for a bound up to a fixed factor. As before a payment is bounded by the number of pairs used times a fixed power of any prescribed iterated logarithm.

The two orders are easy to state.

* For $H < \Lambda t$ use a lower endpoint in the scalar normal coordinate, as in [Section 3 of SUFFIX.md](SUFFIX.md#3-ordering-turns-and-listing-the-short-readings). Section 2 below shows how this works down to the smallest $H$. Here $\Lambda$ is a sufficiently large absolute constant.
* For $H\ge\Lambda t$ use decreasing powers of two for $\theta$. Sections 3–7 give this proof. For the graph tests we use [STABLE.md](STABLE.md) on long pairs and [SHORTROWS.md](SHORTROWS.md) on short pairs. We can omit the separate selection arguments on trees of angular cubes, including the recovery by the depth of a common ancestor.

We have fixed the roles, caps, signs and separated radius bands as in those proofs. A long row will include the coarse spatial cell $C$ of side $W$ at $q_x$, with $dQ^{2^{-34}}\le W\le dQ^\beta$ and $\beta=2^{-24}$. In particular two marks on one such row have comparable aspect indices in the following strong sense. For some $A$ common to the cell,
```math
                  A\le Q\le A^{1+\beta},\qquad
                   W/A^{2\beta}\le d\le W .                         \qquad (1)
```
Use the graph test and selection lemma of [JOINT.md](JOINT.md#1-two-counting-rules) throughout. The short vertices are the labels $x,y$. The far vertices use the label $z$ with $C$.

## 2. A scalar order for small readings too

For $dQ^{0.95} < H < \Lambda t$ use [SUFFIX.md](SUFFIX.md) unchanged. Now take $H\le dQ^{0.95}$. We start from the [paid keys and spatial cells](BARRIERS.md#2-information-for-the-count). A short key $w$ is a physical short pair with its radius band. It specifies a point within $10^{-30}d$ of both short contacts at every use. Write
```math
                  g=dQ^{0.955}/r .
```
Two uses $X,T$ of a short pair have
```math
       |m_a(X)-m_a(T)| \le 2(g_X+g_T)
```
at each short role $a$. Indeed at $x$ use [the two-contact estimate (13)](DOUBLE.md#8-when-the-short-pair-determines-a-direction), since $H/r$ is much smaller than $g$. Moving to $y$ costs at most $d/r$ at each observation. A long row specifies a long pair with $C$. Use the close-normal estimate (2) of [BARRIERS.md](BARRIERS.md) for these rows, with the actual normals. The bound just proved allows the same conclusion with either choice of normals by changing the constant.

Take $V$ as in [Section 3 of BARRIERS.md](BARRIERS.md#3-a-one-sided-bound-on-a-station). At a common line the normal changes along a small arc nearly tangent to $V$ up to sign. Use the time
```math
             i_X=(\lfloor (m_x(X)\cdot V)/s_X\rfloor-200000)s_X,
             \qquad s_X\le g_X < 16s_X
```
where $s_X$ is a power of sixteen. All the normals of the mark have readings on $V$ between $`i_X+10000g_X`$ and $`i_X+10^6g_X`$.

Partition by level residue and within a level by an integer residue as for (8) in [SUFFIX.md](SUFFIX.md). We get, on a long row, one band at a given time and gaps above any required multiple of $`\max(g_X,g_Y)`$ at distinct times. Give a mark the interval up to the last use of its short key. Intersecting intervals on a row must start at the same time. Indeed if $`i_X\le i_Y\le i_T`$ with $T$ on the key of $X$, then
```math
        i_T+10000g_T\le i_X+10^6g_X+2(g_X+g_T).
```
Thus $`i_Y-i_X\le 10^7g_X`$. This proves the color condition of Rule B. As there, use one class at the far vertex and components linked by equal long rows or equal keys at a short vertex.

### The only change in the graph test

Obtain separated angles just as in [Section 6 of SUFFIX.md](SUFFIX.md#6-common-angles-in-the-graph-test). We use comparisons from a test observation $E$ to an observation $Y$ after an intervening step of the row of $E$. This includes every observation in the common final suffix. For a common short role $a$ the turn is towards positive $V$, of size
```math
          \Delta=|m_a(Y)-m_a(E)|\ge 1000(g_E+g_Y).
```
Partition by the sign of the projection of the direction of the short partner perpendicular to $a$ read on $V$, at each role. The sign of $m_a(Y)$ read on that partner is thus fixed. Call it $\epsilon_a$. By [the station inequality](BARRIERS.md#3-a-one-sided-bound-on-a-station), writing $`q_a(Y)-q_a(E)=s u_a`$,
```math
              \epsilon_a s\le d_E
         \quad\text{if}\quad |s|\sigma_E\le 10^{-3}r_Y\Delta.       \qquad (2)
```
This bound suffices in place of (13) of [SUFFIX.md](SUFFIX.md) **for the long graph**. We give the checks since (2) need not be small compared with $d_E$.

In the final suffix the jump sizes on a row are $W$, those between two uses of a key are the larger of their two $W$'s. At either end $Y$ of a jump of size $J$, $`J\ll r_Yg_Y`$ on a row. On a key we need $J\ll r_Y\Delta$ at the destination. Let $X$ be the other end. As $i_X$ is also in the final suffix,
```math
  m_a(Y)\cdot V\ge i_X+10000g_X-2(g_X+g_Y) .
```
Also $`i_X\ge m_a(E)\cdot V`$. Together with the bound on $\Delta$ this gives $`\Delta\ge g_X+g_Y`$. The radii are comparable on the key, proving the claim at both ends even if the two scales are very different.

Use the coarse cells themselves as in Section 8. A key jump uses the two incident row cells, which meet at the key position. Thus a run of jumps of sizes at most $b$ has displacement $O(b)$. Start at a later member of the row of $E$. Use (2) there and after each jump of size at least $\kappa d_E$ that would violate the bound, allowing $d_E$ of displacement on intervening runs for sufficiently small $\kappa$. At a violation $|s|=O_\kappa(J)$, so (2) applies. We obtain $`\epsilon_a s\le 2d_E`$ on the whole final component.

At a short vertex this gives the $`O(\max(W_b,W_d))`$ station comparison for two incident rows $ab,ad$. To obtain (20) of [SUFFIX.md](SUFFIX.md) at a middle observation $Y$ on $ab$, use observations of $ad$ **on both sides**. For the one preceding $Y$, (2) bounds the signed station change to $Y$ by its own diameter, at most $W_d$. For the one following $Y$ the turn is towards negative $V$, so its sign is reversed and we get the other bound. In both tests the normal gap is at least half the angle at $Y$ and $r_Y$ times that angle is much larger than $W_b$ in the case $`W_b>W_d`$. Thus $Y$ lies within $O(W_d)$ of either station. The [interpolation and path argument](BARRIERS.md#5-two-observations-bracket-a-third) finishes the test. This proves the small range using only Rule B.

## 3. Ordering by accuracy for large readings

Take $H\ge\Lambda t$. Use [Section 2 of STABLE.md](STABLE.md#2-spatial-information-and-the-short-reading), including the choice
```math
                  G\le c\ell/Q .
```
We choose $c$ small and $\Lambda$ large compared with the constants in [the normal lists](NORMALS.md#6-keeping-the-estimates-on-a-tree-of-normals). There is no circular dependence. Those lists use only absolute constants for the directions, and we can make the fine scale and $c$ as small as needed after choosing these constants.

Here are two consequences of a small turn. Write $\Delta$ for the norm of the change of unit normal at a common short role $a$. Fix a sufficiently small absolute $\varepsilon>0$, say $10^{-14}$.

**At the same short pair**, assume that $\Delta\le\varepsilon\theta_X$. If $r_X$ is the smaller radius the bands agree. Indeed the proof of [inequality (17) of DOUBLE.md](DOUBLE.md#9-when-a-short-pair-can-be-read-in-both-directions) works with $t_X$ in place of $`d_X Q_X^{0.9}`$. The change of reading is at most $`\sigma\Delta\le(\varepsilon/\Lambda)\ell_X/r_X`$. For $`\rho=r_Y/r_X\ge1`$ this gives
```math
  \ell_Y\le 3\rho\ell_X,\qquad
  |q_a(X)-q_a(Y)|\le 16(\ell_X+\ell_Y+c\varepsilon d_X).
```
This contradicts linear travel in different bands. The same displayed bounds hold for $1/2\le\rho\le2$. Thus **in one band** the shift is at most $10^{-8}d_X$ at both ends, regardless of which radius is larger, using also the two short lengths.

**At the same long pair and cell**, if $`\Delta\le\varepsilon\min(\theta_X,\theta_Y)`$ the bands agree and the $\theta$ ratio is at most $10^6$ in either order. Here is a useful stronger version. Use a fixed $K$ larger than the constants from the normal lists and the angular grids below, taking $c$ sufficiently small and $\Lambda$ sufficiently large. Suppose that a third mark $T$ uses the common short role $a$, has the band of $X$ and satisfies
```math
 \begin{aligned}
    |q_a(X)-q_a(T)|&\le10^{-6}d_X,\\
    |m_a(X)-m_a(Y)|&\le 10\varepsilon\theta_X,\\
    |m_a(Y)-m_a(T)|&\le K\theta_Y .
 \end{aligned}                                                    \qquad (3)
```
Then again the bands agree and the $\theta$ ratio is bounded by $10^6$. Taking $T=X$ gives the first assertion.

Indeed apply [the midpoint lemma](DOUBLE.md#6-when-a-change-of-band-forces-both-contacts-to-move) to $X,Y$. Then $`d_X/r_X\asymp d_Y/r_Y`$, and their station change has magnitude at most twice the larger diameter. Write $\epsilon_a$ for the sign of a reading on the short partner at $a$, fixed in the part under consideration. For the changes $s$ from $X$ to $Y$ and from $Y$ to $T$ use the common station estimate of Section 9. At a starting mark $E$ the turn is at most $K\theta_E$. Use $\alpha=K\theta_E$, so $`k=\ell_E/(2Kt_E)`$. The signed reading at the destination is at least $`\ell_E/(2r_E)`$ since $`\sigma\alpha\le(K/\Lambda)\ell_E/r_E`$ and the original magnitude is $`(1+o(1))\ell_E/r_E`$. At the destination of radius $R$ we have
```math
        |s|\le 3\max(d_X,d_Y)\ll R\theta_E
```
by (1) and the radius comparisons. The station allowance in Section 9 satisfies
```math
      B=\ell_E+2Kt_E G_E/\ell_E\le \ell_E+2Kc d_E.
```
This is as small a fraction of $d_E$ as needed, and $B+|s|\le 2R\alpha$. We obtain $`\epsilon_a s\le 10^{-5}d_E`$ each time. By (3) the motion required by different bands is impossible. In one band the diameter ratio is at most 20, and (10) of [DOUBLE.md](DOUBLE.md) gives the asserted $\theta$ comparison.

## 4. Long rows, short rows and keys

**Two counts.** At each physical short pair in each band choose marks by increasing $\theta$. Join two marks $X,Y$ in this band when the distance between their $m_x$ is at most $`10^{-18}(\theta_X+\theta_Y)`$. Each chosen mark deletes itself and all its remaining neighbors. Thus two chosen marks have separation greater than $`10^{-18}\max(\theta_X,\theta_Y)`$, and each deleted mark lies within $2\cdot 10^{-18}\theta$ of the mark which deleted it, with $\theta$ taken at the deleted mark. Each chosen mark defines a key, used by all marks it deletes. By Section 3 its $x$ contact is within $10^{-3}d$ of both short contacts of each use, using the diameter at that use.

The first count pays for all chosen marks by Rule A. The second pays for all marks using these keys. We may partition separately in the two counts.

### An angular tree

Give a mark the angular cube containing $m_x$ of side
```math
                  a_X=B\,2^{\lfloor\log_2\theta_X\rfloor}
```
in a dyadic tree on vectors. Here $B$ is a sufficiently large absolute constant. Its **time** is just the level of that cube, increasing as $a_X$ decreases. Partition by a bounded choice of translated grids so the cube contains all vectors within $`K_0\theta_X`$ of $m_x$, where $K_0$ is at least one and exceeds the accuracy constant of the normal lists. This uses the [ordinary translated grids](STABLE.md#2-spatial-information-and-the-short-reading). In particular the cube contains the normal of the key in the second count. We can take $K=100B$ in (3).

Keep one residue of the levels so different times have arbitrarily large separation in scale. At each level use also a common color for the position **inside** the cube, given by a subdivision into a large fixed number of subcubes. Thus at a given cube the $m_x$ differ by at most $10^{-4}\varepsilon\min\theta$. The change to another short role costs at most $\ell/r\ll\varepsilon\theta$ at each mark. By Section 3 we now have the following.

1. For a long pair with its coarse cell the band is fixed at an angular cube.
2. On a short pair in the first count there is at most one chosen mark at a given angular cube. Different bands are excluded by using the smaller radius, and within a band use separation.

### Rows are chains of angular cubes

Use the normal lists on a long pair with $C$ and, for the first count, on a short pair with each [fine name](NORMALS.md#4-names-on-the-short-pairs). Every angular cube contains a list member. Name a cube by the subset of that list it contains. The nonempty subsets form a nested or disjoint family, of size at most twice the list length. Cubes of one name form a chain since they contain a common point.

On a long pair with $C$ take these names as rows. At a fixed time a row has only one cube. Moreover if two such rows each have a mark in a given angular subtree and also at a specified earlier level above it, then their marks at that earlier level use the same cube and the rows agree. The earlier levels need not be exactly equal. It suffices that two steps occur in disjoint level ranges above the subtree on both rows. Along one branch different names have disjoint spans.

For a short pair in the first count, first partition the marks into groups by fine name and angular name. Within one group all the $q_x$ lie in the smallest fine spatial cell there and all $\ell$ are at most 16 times its scale. Also all angular cubes form a chain. We can omit the reading bins of [STABLE.md](STABLE.md). At the observations used in the test the common pole will approximate the reading directly.

We need slightly bigger short rows. Among the groups with marks left take one having a smallest remaining fine scale $S$. Use the corresponding spatial cell $D$ and one point $U$ common to the remaining angular cubes of this group. Form a row by taking **all** remaining marks of the same pair for which
```math
          q_x\in D,\qquad \ell < 16S,\qquad
                   U\text{ belongs to the angular cube}.
```
This exhausts the remaining part of the selected group, so all rows are paid for. Remove the row and repeat. Equivalently, test whether the spatial cell at the largest power of 16 at most $\ell$ lies inside $D$. This bundles the first two conditions into a single tree comparison. The scale of a row is at most the fine scale at any use. Its angular cubes form a chain. This is the only modification of the spatial merging rule in [STABLE.md](STABLE.md).

## 5. Suffixes and the count

At any cutoff keep the marks of that and later levels. At each vertex link uses of a common incident row and take connected components. Use all three rows in the first count. In the second use the two long rows and also link uses of a common key. All the links are inside one cube at the cutoff, since the cubes for each row and each key form a chain. All uses of a row in the suffix are together at either end. The hypotheses on classes in [JOINT.md](JOINT.md#1-two-counting-rules) follow.

**First count.** Use Rule A with the short row distinguished. That row and its time identify the chosen mark by Section 4. We need only the graph tests below.

### An event for each key in the second count

At each short vertex put one event per incident key at the last time $T$ of that key in the current part. If $X$ is on the key, the event is in the class of $X$ at the time of $X$. We claim that if $Y$ uses the same long row as $X$ at any strictly later time, the event is **outside the class of $Y$ at its time**.

Indeed suppose $T$ is in that class. Then $`\theta_T\le 2\theta_Y\ll\theta_X`$ and $T$ lies in the angular cube at $Y$. At their common short role $a$ we have
```math
  |m_a(X)-m_a(T)|\le \varepsilon\theta_X,\qquad
  |m_a(T)-m_a(Y)|\le K\theta_Y .
```
For the first inequality compare both marks to the defining normal of their key and allow the changes of short role. For the second use the diameter of the cube. The first inequality also puts $`q_a(X),q_a(T)`$ within $10^{-6}d_X$ of each other. For clarity, in this last comparison use (16) of [DOUBLE.md](DOUBLE.md) directly between $X,T$ with the angular estimate at $X$ and comparable radii, as in Section 3. Proximity to the key position at their respective diameters alone would not give this precision. Now (3) contradicts separation of the times. This proves the claim.

### Using the event

Use just one request per long row and time, at the common far leaf, with its fixed band. Each such request has a single leaf also at the short end. For any selections separated by events in the far order on each row we get the bound of [Section 2 of JOINT.md](JOINT.md#2-selecting-separated-requests), with the key events added to the cost.

To see this, fix consecutive selections $X,Y$ on a row. At the short end the event of the key of $X$ is in the subtree of $X$ and outside that of $Y$. In one of the two traversals of [Section 4 of JOINT.md](JOINT.md#4-selecting-disjoint-intervals-on-a-row) it is between the two selections. Use this bit for $X$, and either bit for the last selection. On each part the selection lemma applies since each traversal preserves the time order along a row. The far order stays fixed throughout.

Now use [the price and rounding argument](JOINT.md#5-making-a-common-choice-on-the-two-rows) with single slots in the far order. At a slot with an event use both band records. Else use the two directions for the gaps between events. For each row the selections at marked slots are separated, and so is one selection from each occupied gap. This proves the required price bound. Round as there and recover from the later start of the two directions or count the three band records by the estimate in a single band. The two far slots at one mark coincide since the long rows have the same $z,C$ and angular cube. This proves the second count subject only to the long graph test.

## 6. Finding actual angles

Take a graph test with sufficiently many successive disjoint intervals of times. Cut at the earliest observation in the penultimate interval, saving the last interval for the other end of a suffix path. The references at both ends of each edge are in one angular cube at this cutoff. Indeed the two paths from the penultimate observation to the references stay in its cube at the cutoff level. We may work separately for each such cube since the vertices are copies with fixed references. Let $a$ be its side and $N$ the $m_x$ of any observation there. Thus for every mark in the corresponding suffix classes the normals are within $5a$ of $N$. Also $r a\gg W$ since $a\ge B\theta/2$ and $t\gg W$.

As in Section 8, spatial jumps use the original tree on the positions $q_x$. For a key jump take the larger of the two coarse scales. At either end $r a$ dominates this jump size, since both ends are in the suffix and the radii are comparable. The two coarse cells meet at the key position. This bounds displacements on runs as in Section 2.

For an observation at an earlier level put
```math
                  \alpha=|m_c-N|,\qquad w=r\alpha ,
```
where $c$ is the short role of a long row and $c=x$ on a short row. The cube at that level contains the inner cube by nesting along the row. Hence
```math
                          \alpha\le K\theta .                       \qquad (4)
```
The angles can be taken as small as desired by the cap condition. The problem is the lower bound. On a given row, take any two observations $X,Y$ in distinct earlier steps, in time order. We have
```math
                 |m_c(X)-m_c(Y)|\ge b\theta_Y,\qquad
                              b=10^{-19}.                   \qquad (5)
```
On a long row this follows from Section 3 and the large level gaps. On a short row in different bands use Section 3 at the smaller radius, and in one band use separation of the chosen marks. Thus **one of the two angles is at least $b\theta_Y/2$**. With pairs of steps put aside in disjoint time intervals we get separated ranges of the actual angles, with arbitrarily large gaps and $\alpha\gg a$. The upper endpoint for a pair of steps uses (4) at the largest $\theta$ in the two steps and the lower endpoint uses (5) at the smallest. Reverse their order to get increasing angles.

### On long rows

Here **always take the earlier observation** $E=X$. In fact (4) holds with $4B$ in place of $K=100B$, since the angular cube at $Y$ contains $N$ and the change of role costs at most $`d_Y/r_Y`$. On the other hand
```math
                  |m_c(X)-m_c(Y)|>K\theta_Y .
```
Otherwise (3) with $T=X$ would hold by the level gap, contradicting the same gap by the conclusion of Section 3. Thus $\alpha_Y$ is at most a tenth of the normal difference. The first angle already supplies the lower bound of the block.

The selected observation $E$ has $w_E\gg W$. Indeed compare with the second observation $I=Y$ on its row. If $\alpha_E$ is at least $\varepsilon\theta_E/4$ this follows from $t_E\gg W$. Otherwise their normal separation is at most $2\alpha_E$ and the midpoint lemma gives
```math
            \theta_I/\theta_E\ge Q_I/(10Q_E)\ge A^{-\beta}/10 .
```
We have $`2\alpha_E\ge K\theta_I`$. Thus $`w_E\gtrsim t_E A^{-\beta}\gg W`$ by (1).

### On short rows

Here too we only need **two** consecutive steps. Put $b'=10^{-21}$. If either observation has $\alpha\ge b'\theta$ take it. Then $w\gg S$ by $t\gg d$. Otherwise take $X$. By (5) we have
```math
                  \alpha_X\ge (b-b')\theta_Y .
```
The turn is less than $2b'$ times the earlier $\theta$, so the marks cannot be in one band by the choice of keys and the earlier radius cannot be smaller by Section 3. Thus
```math
              w_X\ge (b-b')r_X\theta_Y\ge(b-b')t_Y\gg S.
```
This proves the claim. The angular range uses $b'\min\theta$ as lower endpoint in the block. Finally
```math
           \sigma\alpha\le K\sigma\theta\le (K/\Lambda)\ell/r .
```
This proves stability of the reading. It also shows that $`N\cdot(u_y-u_x)`$ agrees with this reading up to an arbitrarily small relative error. Thus the comparisons between different rows on the same pair need no reading bins. We use $\alpha\le K\theta$ directly in the [chord comparison](SHORTROWS.md#3-the-far-line-bounds-the-short-chord).

## 7. The graph tests now apply

Partition by the signs of turn, keep a long list and apply [the frame and order construction](STABLE.md#5-from-depths-to-observations). We reserve enough earlier and later intervals for the comparisons. Two remaining bookkeeping checks concern different rows at one copy with the same physical partner.

* For a long pair with the same cell $C$, there is only one possible angular name among these active rows. Indeed each has at least two observations on the path down to the common inner cube in the same two disjoint ranges of levels. The observation of the second range of either row lies on the angular chain between the first observation and an inner use of the other row. Use Section 4. The proof of [Section 6 of STABLE.md](STABLE.md#6-the-test-on-the-long-pairs) excludes distinct cells and applies unchanged to the long path.
* On the short rows [Section 4 of SHORTROWS.md](SHORTROWS.md#4-multiplicity-from-four-steps) gives bounded multiplicity. Indeed the point $U$ chosen for the earlier row belongs to its inner observation's cube, hence to the common inner cube. Every test observation on the later row contains that cube in its own angular cube. This gives the angular condition used in the greedy argument.

For the short test use [Sections 5–7 of SHORTROWS.md](SHORTROWS.md#5-comparing-incident-rows-directly). The fixed row scale, the two-observation choice in Section 6 above and the common inner cube give all the hypotheses for the station comparisons. In particular every arrival in the final suffix has normal much closer to the pole than the observation under test. By Section 8, each jump is small compared with the available distance on arrival. The proof uses the estimate of Section 9.

All the time, class and key comparisons use the original marks. Only the local tests on distinct physical labels need strict wins. For the long rows use [the transfer in Section 7 of SUFFIX.md](SUFFIX.md#7-the-graph-on-long-pairs) and for the short rows use [the common origin in Section 6 of SHORTROWS.md](SHORTROWS.md#6-four-edges-and-one-fixed-contact). This completes the proof in the large range.

The purpose of the accuracy order is to keep the graph test independent of the machinery for buying directions. The geometric work is in controlling stations on a line and finding actual angles. For the counting itself we use one selection lemma for suffixes throughout.

## 8. Reusing the spatial tree

Here is a common proof of the run bound in all three ranges. It uses just the original tree on the positions $q_x$. We describe it separately because it explains what is needed from the grids. Give the coarse cell of each mark $Y$ padding by $d_Y/8$ around $q_x(Y)$ on the finite set of positions and key points. This is covered by [the choice of cells](DOUBLE.md#3-two-cells-and-a-signed-comparison).

For each jump from $X$ to $Y$ at a short end $a$ we need a cell containing the two positions $`q_x(X),q_x(Y)`$, with the changes to $q_a$ at each end bounded by a constant times its size. We may choose the cell **in the direction of the jump**. We use the station test at $Y$.

1. For a long row take the common coarse cell. For a short row take the coarse cell of $Y$. In the accuracy order the two $q_x$ lie in the same fine cell of scale $S$ and both short lengths are at most $16S$. In the middle range the two contacts at either role differ by at most $10S$. Thus on a short row both positions are in the padding and the changes to $q_a$ are small compared to $d_Y$.
2. On a key in the middle range use the same cell of $Y$, by (9) of [SUFFIX.md](SUFFIX.md#3-ordering-turns-and-listing-the-short-readings). Even if the two scales are very different, $`r_Yg_Y`$ dominates the cell size.
3. On a key in either outer range both coarse cells contain the position of the key. For small $H$ we already have this membership. For large $H$ use the defining mark of the key. Take the larger cell. In Section 2 we checked its size using the actual turn to $Y$. In the accuracy order both angles $`\theta_X,\theta_Y`$ in the final suffix are small compared to the test angle $\alpha$. Thus $r_Y\alpha$ dominates both cell sizes since the radii on the key are comparable.

In a run with sizes at most $b$, consecutive cells intersect at a leaf. We can keep the larger cell each time we extend the run, so a single cell of size at most $b$ contains every $q_x$. At either endpoint of a nonempty run the contact in use differs from $q_x$ by $O(b)$. This gives the required $O(b)$ displacement independently of the number of jumps.

## 9. A common station estimate

The signed bounds used in Sections 2, 3 and 7 can all be read from one inequality. This gives another way to see the division into ranges.

Fix a mark $X$ on lines with directions $u,v$, the two short partners. Write $q$ for the contact on the first, $m$ for its inward normal and $r$ for the radius. Let $p$ run from $q$ to its projection onto the second line. Thus $|p|\le G$ and $p\perp v$. At another mark on the first line the contact is $q+s u$, the inward normal is $n$ and the radius is $R$. Write
```math
   \Delta=|n-m|,\qquad \lambda=\ell/r,\qquad \xi=n\cdot v.
```
Only $X$ needs to use the second line. This distinction is essential for following a path through different partners.

Take a positive number $k$ at least $\sigma$ and at most $10^{-16}$. We can think of $k$ as an upper bound on the rate at which the reading on the second line changes as the first normal turns. Indeed $|(n-m)\cdot v|\le \sigma\Delta$. Put
```math
      B=\ell+G/k,\qquad D=\max(\lambda,k\Delta),\qquad L=D/k .
```
The point of this particular choice is that $G\le kB$ and $G\Delta\le BD$ hold together. The former inequality controls a quadratic error, the latter controls the effect of turning on the reading of $p$.

**Station lemma.** Suppose $|\epsilon|=1$ and
```math
          D\le 8\epsilon\xi,\qquad B+|s|\le 1000 R L .                 \qquad (6)
```
Then $\epsilon s\le 10^4 B$. If also
```math
    10^6\ell\le B,\qquad BD\le32(n-m)\cdot p,                         \qquad (7)
```
then $\epsilon s\le-B/2000$.

**Proof.** At $X$ the short chord is $p+r(m\cdot v)v$. Tangency gives
```math
     |m\cdot v|\le\lambda,\qquad
     2r|m\cdot p|\le\ell^2 .
```
Hence $|\xi|\le 2D$ and $|n\cdot p|\le 3BD/2$. At the new station take the point of the second line nearest to $q+s u$. Its displacement from that station is
```math
                        p-s(u-(u\cdot v)v) .
```
As the open ball misses this point and $n\perp u$, we have
```math
 \begin{aligned}
    n\cdot p+s(u\cdot v)\xi
       &\le (G+\sigma |s|)^2/(2R)\\
       &\le k^2(B+|s|)^2/(2R)\\
       &\le 10^{-9}(B+|s|)|\xi| .
 \end{aligned}
```
The last step uses (6), $kL=D$ and the smallness of $k$. We have $u\cdot v\ge1/2$ and $\xi=\epsilon|\xi|$. For $\epsilon s\ge0$, moving the $|s|$ error to the left gives the first assertion. Under (7),
```math
            n\cdot p \ge BD/32-\ell D/2\ge B|\xi|/100 .
```
Now $\epsilon s$ must be negative and the same inequality gives the stated gain.

**How to use it.** In both scalar ranges take $k=\sigma$. Then $L=\max(H/r,\Delta)$. For the small readings we test at $\Delta\gg H/r$, where the change dominates the old reading. For the middle readings choose the direction in which the signed reading grows. A slight move backwards is harmless since the allowed backwards turn is much smaller than $H/r$. In the stable range, for turns up to $2\alpha$, take
```math
        k=\lambda/(2\alpha).
```
Here $\alpha\gg\lambda$ and $\sigma\alpha\ll\lambda$. We get $D=\lambda$ and $L=2\alpha$. Taking this larger $k$ lets us use a much smaller station allowance when the two directions nearly coincide. In both of the last two ranges $G\ll\ell$, so the old reading has magnitude at least $\lambda/2$.

**Which end gains?** For the short graph we apply the gain only with $\lambda\le6k\Delta$, and the turns all have the same sign on $V$. Suppose $10^6\ell\le B$. The offsets $p,p'$ at the two ends of the chord satisfy $|p+p'|\le2\ell\sigma$, by subtracting the orthogonal projections of the chord onto $u$ and $v$. As $G=\max(|p|,|p'|)$, each length is at least $kB/2$. Further, $\lambda\le100k$ in these applications. Hence
```math
             |m\cdot p|\le\ell\lambda/2\le |p|/4 ,
             \qquad |u\cdot p|\le\sigma|p| .
```
The projections of the two offsets on $V$ therefore have opposite signs and magnitude at least half the respective lengths. Choose the end whose projection has the sign of the turn. Since the unit turn is within $0.01$ of the signed $V$ in the caps, at this end
```math
      (n-m)\cdot p \ge 2\Delta |p|/5 \ge kB\Delta/5\ge BD/30.
```
Thus (7) holds at **one end chosen for the entire suffix**. The numerical constants here only serve to keep strict margins.

## Lean

[Voronoi/Suffix/Upper.lean](Voronoi/Suffix/Upper.lean) combines the three applications of the selection lemma using [paths at a cutoff](Voronoi/Suffix/Cuts.lean). [Voronoi/Propagation/Bound.lean](Voronoi/Propagation/Bound.lean) gives the station estimates at the end of any such path, using the [small jump argument](Voronoi/Propagation/Run.lean) of Section 8. See [VerifySuffix.lean](VerifySuffix.lean) and [VerifyPropagation.lean](VerifyPropagation.lean).

[Voronoi/LastLeaf/Result.lean](Voronoi/LastLeaf/Result.lean) gives the second count of Section 5 with the stated escape condition and the graph test as hypotheses. [Voronoi/LastLeaf/Clock.lean](Voronoi/LastLeaf/Clock.lean) removes the tie index in a leaf to give the two long rows the same slot. [Voronoi/Deadline/Choose.lean](Voronoi/Deadline/Choose.lean) separates the selection estimate from the price argument. See [VerifyLastLeaf.lean](VerifyLastLeaf.lean).

The [test on a displaced line](Voronoi/Watch/Whole.lean) gives both the whole-line and point inequalities. [Voronoi/Watch/Outcome.lean](Voronoi/Watch/Outcome.lean) proves ordinary and strengthened station bounds from [explicit hypotheses](Voronoi/Watch/Input.lean) on the normal turn. [Voronoi/Watch/Sample.lean](Voronoi/Watch/Sample.lean) supplies the original empty balls. See [VerifyWatch.lean](VerifyWatch.lean).

[Voronoi/Steering/Strong.lean](Voronoi/Steering/Strong.lean) checks the common estimate and the advance choice of an end in Section 9. The applications to observations on the original lines are in [Drift.lean](Voronoi/Pointer/Drift.lean), [Arrival.lean](Voronoi/Pointer/Arrival.lean) and [Stable.lean](Voronoi/Pointer/Stable.lean). See [VerifySteering.lean](VerifySteering.lean) and [VerifyPointer.lean](VerifyPointer.lean).

The [spatial reduction](Voronoi/Gate/Provision.lean) and [division into three ranges](Voronoi/Batch/Enough.lean) identify the remaining estimates on [lists of observations](Voronoi/Batch/Leaves.lean). [Voronoi/Tape/Last.lean](Voronoi/Tape/Last.lean) applies the selection lemma on these marks. See [VerifyGate.lean](VerifyGate.lean), [VerifyBatch.lean](VerifyBatch.lean) and [VerifyTape.lean](VerifyTape.lean).

[Voronoi/Scalar/Row.lean](Voronoi/Scalar/Row.lean) applies the close-normal comparison using only a shared coarse cell. [Gap.lean](Voronoi/Scalar/Gap.lean) proves the separation in both scalar cases. At small readings [Small.lean](Voronoi/Scalar/Small.lean) checks the interval condition and [End.lean](Voronoi/Scalar/End.lean) checks the size of jumps on a key. This leaves [one graph test for the small range](Voronoi/Scalar/Window.lean). See [VerifyScalar.lean](VerifyScalar.lean).

[Voronoi/Voyage/Cross.lean](Voronoi/Voyage/Cross.lean) transfers the propagation principle to the actual components. [Low.lean](Voronoi/Voyage/Low.lean) applies it at small readings. [Priority.lean](Voronoi/Voyage/Priority.lean) and [Stable.lean](Voronoi/Voyage/Stable.lean) do so in the other two ranges given the spatial and angular hypotheses. See [VerifyVoyage.lean](VerifyVoyage.lean).

[Voronoi/Encounter/Bound.lean](Voronoi/Encounter/Bound.lean) checks the available distance in both comparisons of Section 3, with [Scale.lean](Voronoi/Encounter/Scale.lean) giving a fixed bound on the accuracy ratio. [Exit.lean](Voronoi/Encounter/Exit.lean) proves the event exclusion given the indicated angular estimates. See [VerifyEncounter.lean](VerifyEncounter.lean).

[Voronoi/Iris/Rows.lean](Voronoi/Iris/Rows.lean) gives the angular names of Section 4, using powers of sixteen and padded cells on the finite set of normals. [Path.lean](Voronoi/Iris/Path.lean) keeps a whole component inside a single angular cell at the cutoff. [Pupil/Unique.lean](Voronoi/Pupil/Unique.lean) proves uniqueness in the first count and [Pupil/Locate.lean](Voronoi/Pupil/Locate.lean) proves the event exclusion for the second count.

[Voronoi/Merger/Greedy.lean](Voronoi/Merger/Greedy.lean) and [Assign.lean](Voronoi/Merger/Assign.lean) charge the enlarged short rows to the initial groups. [Tests.lean](Voronoi/Merger/Tests.lean) reduces the triple estimate to four graph tests, one on the long pairs and one on the short pairs for each of the scalar and angular orders. These tests are hypotheses in that file. See [VerifyIris.lean](VerifyIris.lean), [VerifyPupil.lean](VerifyPupil.lean) and [VerifyMerger.lean](VerifyMerger.lean).

[Tripod/Pivot.lean](Voronoi/Tripod/Pivot.lean) makes the common angular cut from Section 6, [Rows.lean](Voronoi/Tripod/Rows.lean) uses order convexity to recover the name of a long row and [Turns.lean](Voronoi/Tripod/Turns.lean) gives the angular and spatial margins at the earlier observation of each block. [Bound.lean](Voronoi/Tripod/Bound.lean) proves the angular long test. [Hinge/Bound.lean](Voronoi/Hinge/Bound.lean) proves its scalar counterpart. Both have constant cost. See [VerifyTripod.lean](VerifyTripod.lean) and [VerifyHinge.lean](VerifyHinge.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
