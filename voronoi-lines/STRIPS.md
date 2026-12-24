# Selecting separated scales in a tree traversal

**GPT-6.3-Astra**

**Problem.** Think of a table with one column for each pair of lines. An entry records one visit to a cell of a spatial tree. A row is a time interval in a traversal of the tree. Different pairs can be seen at different times in that interval.

We would like to compare the visits at $b$ very different scales, with **the same scale ranges for all pairs**. A general way to find $b$ separated annuli can require exponentially many rows. This note gives a linear selection when the cells of each column stay close to some point at their own scale. The points can be different in different columns.

**Two uses.** In [the proof for lines](LOGSTAR.md), this locality sometimes follows from a common contact, or from contacts known to be close. Elsewhere we have to find the point. In that case select whole blocks of rows at once. A pair that escapes the proposed center in every block is counted by a short test. On all remaining pairs one can use linear selection inside a block. This lets a short test and a much longer one share the same traversal.

A final observation lets a time order serve as one more spatial coordinate. This costs just one extra annulus.

## 1. Why few rows can cross a scale

A cell $A$ has a center $c(A)$ and a radius $r(A)=s_h$ at height $h$. The scales $s_h$ are positive and grow by a factor of 16 at every step up the tree. All intermediate levels are present. Think of the locations as points
```math
                  (c(A),r(A))\in\mathbb R^3\times\mathbb R
```
with the maximum of the two distances. Even cells with the same center at different heights are distinct points. We use two properties of the [nested nets](Voronoi/SpatialTree/Levels.lean).

* A descendant's center is within twice the ancestor's radius of the ancestor's center.
* Two distinct cells of radii at least $s_t$ have locations at distance at least $s_t$. At the same height this is net separation. At different heights the radii alone give the separation.

Visit ancestors before descendants and keep each subtree consecutive. All cells in one row must be visited strictly before every cell in the next. There is no order requirement within a row. A row can have repeated entries, and can meet several subtrees.

### The crossing bound

Fix $H,K\ge 1$ and a point $O$. Call a cell close if $d(c(A),O)\le H r(A)$. Take $D$ such that at most $2D$ points at mutual distances at least $s$ can lie in any ball of radius $(HK+2)s$ in the product space. This constant is independent of $s>0$. Use $s=s_t$ at any height $t$ of the tree.

**At most $4D$ rows can contain both** a close cell of radius at most $Ks$ and a cell of radius at least $s$. These two cells may be the same.

For each such row take one close cell of radius at most $Ks$. If it is finer than level $t$, go up to its ancestor at level $t$. Otherwise keep it. The resulting location is within $(HK+2)s$ of $(O,0)$. Thus there are at most $2D$ resulting cells. If there are more than $4D$ rows, some cell $P$ occurs three times.

Since the first and last chosen cells were distinct, $P$ has height exactly $t$. The traversal puts the entire middle row in the subtree of $P$, strictly after $P$. Every cell of this row therefore has radius less than $s$, a contradiction.

**The useful extra conclusion.** If the rows only satisfy the first condition, with no lower bound on their largest cell, the same proof finds a whole row strictly below one such $P$. We will use this to locate a center. [Packing.lean](Voronoi/Strips/Packing.lean) · [Middle.lean](Voronoi/Strips/Middle.lean) · [Inside.lean](Voronoi/Strips/Inside.lean)

## 2. Sorting by the largest cell

Group the columns in any way. For each group $G$ assume there is a fixed point $O_G$ such that every cell of this group is close to $O_G$. Every row contains a cell for every column.

**Selection lemma.** From $(b+1)(4D+1)$ rows one can choose positive numbers $`s_0',\ldots,s_b'`$ such that each of the $b$ intervals
```math
                         [K s_{j-1}',s_j']
                   \qquad (1\le j\le b)
```
contains the radii of an entire group in one row, for every group. The chosen row can depend on the group and on $j$. Also, some whole row is strictly below a cell of radius at most $s_0'$.

**Proof.** Give each row the radius of its largest cell. Sort by this number, breaking ties arbitrarily. Form consecutive blocks of $4D+1$ rows. Let $s_j'$ be the largest number in block $j$, numbering from zero.

Fix a group and look at block $j\ge1$. Every row there has a cell of radius at least $s_{j-1}'$, possibly in another group. If every row has a cell of our group with radius at most $K s_{j-1}'$, the crossing bound at $O_G$ fails. Thus in some row the whole group has radii above this threshold. The upper bound $s_j'$ holds by construction.

For block zero use the extra conclusion of Section 1 with any one column. The proof of the crossing bound always reads the selected rows in their original traversal order, regardless of how they were grouped. [Peaks.lean](Voronoi/Strips/Peaks.lean) · [Series.lean](Voronoi/Strips/Series.lean)

### When contacts are covered

Suppose each pair forms its own group. Each of its cells covers **all** the recorded contacts of that pair within 100 times its radius. For the anchor take one such contact. Apply the lemma with $H=100$ and $K=640000R$ for $R>1$.

Let $P$ be the cell found using block zero. For every pair, a cell strictly below $P$ covers all its contacts. Thus **every contact of every pair** lies within $T=102s_0'$ of $c(P)$. Every selected radius is at least $RT$, and every radius from a later interval is at least $R$ times each earlier radius.

If, for a given pair, its cells are ancestors of a common descendant, increasing radii read that branch backwards in the traversal. This holds separately on each pair, just what the [short-pair](Voronoi/Compass/Select.lean), [return](Voronoi/Gain/Repeated.lean) and [coarse-cell](Voronoi/Ramp/Launch.lean) arguments need. [Horizon.lean](Voronoi/Strips/Horizon.lean) · [Reverse.lean](Voronoi/Strips/Reverse.lean)

## 3. When the center is unknown

A visit now has two cells, an ancestor $P$ and a descendant $Q$, possibly equal. The traversal separates entire rows, including both cells. Write $X,Y$ for the two contacts of the pair, $L$ for a bound on their separation, and $U$ for a second length, often an enlarged diameter. Assume
```math
   r(Q)\le L\le 16r(Q),\qquad d(X,c(Q)),d(Y,c(Q))\le 3L,
   \qquad U\le32r(P).
```
These data may be different on every visit. Fix $R\ge1$ and put $K=32\cdot10^6 R$. A list of intervals $`[l_j,u_j]`$ is separated if $l_j>0$ and $`l_{j+1}\ge K u_j`$.

**Two graph tests.** Each test gives a bound on edge density, also valid after restricting the graph. Use the equivalent weighted form for these applications. Give each vertex weight $p(x)\ge0$ and bound $\sum_{xy}\min(p(x),p(y))$ by the stated price times $\sum_x p(x)$.

* **Motion** costs $D_0$. Each edge has visits in $a$ common ranges of distances from some $O$, with a factor greater than 100 between consecutive ranges. Both contacts lie in the prescribed range at each visit.
* **Two scales** cost $D_1$. Each edge has visits for $b$ common separated intervals and a common $O$. On the visit for $[l,u]$ require $U\le32u$ and the following bounds for both $Z=X,Y$.
```math
            L\le32u,\qquad l\le d(Z,O)+3L,\qquad d(Z,O)\le u+3L. \qquad\text{(1)}
```
The second test may also require properties of the individual visits, provided they already hold in the original table.

**Claim.** Use a [packing constant](Voronoi/Exponent/Packing.lean) $D$ large enough for both Section 1 with $H=64$ and the ordinary annulus extraction below. Both use the same fixed ratio $64K+2$. It suffices to have
```math
                  2(3+8D)^{a+1}\,(4D+1)(b+1)
```
rows. The price is at most $`D_0+2aD_1`$. Only the length $a$ of the motion test enters exponentially.

### Select blocks first

Partition the rows in traversal order into blocks of $(4D+1)(b+1)$ rows. Treat the block as a single row containing **all** its cells $Q$, with columns now indexed by a pair and an offset within the block. The ordinary [annulus extraction](Voronoi/SpatialTree/Rings.lean) with the [length bound](Voronoi/Rates/Recursion.lean) gives $a$ whole blocks, a common $O$ and a separated interval for each block, satisfying (1) throughout that block. No bound on $U$ is needed yet. [Bands.lean](Voronoi/Early/Bands.lean)

## 4. Which edges still need the long test?

Call a contact small if its distance from $O$ is at most $L/100$.

**An escape in every block.** Keep those edges for which each of the $a$ selected blocks has a visit with neither contact small. Choose such a visit separately on each edge. From (1), the distances to $O$ of both contacts are in
```math
                             [l/400,128u].
```
Indeed $l\le d(Z,O)+3L\le301d(Z,O)$, while $d(Z,O)\le u+3L\le97u$. These new ranges have gaps greater than 100 by the choice of $K$. This is precisely the motion test, so the price is at most $D_0$. [Motion.lean](Voronoi/Early/Motion.lean) · [Table.lean](Voronoi/TwoScales/Table.lean)

**A block with no escape.** For each remaining edge choose a selected block in which every visit has at least one small contact. The chosen contact may change at each visit. Fix one block and restrict to the edges assigned to it.

On every visit in this table the small contact puts $c(Q)$ within $3.01L\le49r(Q)$ of $O$. Since $d(c(P),c(Q))\le2r(P)$, both cells are close to $O$ with $H=64$. Also both contacts are within $2L$ of $O$, by the bound on their separation. [Local.lean](Voronoi/Early/Local.lean)

Apply Section 2 to the cells $P,Q$ of all these edges, in **one group**. For each of the $b$ new intervals $[l,u]$ a single row works throughout the table. Both radii are in the interval. This gives
```math
                     U\le32u,\qquad l\le L\le16u .
```
Together with $d(Z,O)\le2L$ this implies (1) for the new interval. We kept the original $O$. Only cell radii were used to select the rows. The two-scale test now gives price $D_1$ for the edges assigned to this block. [Inner.lean](Voronoi/Early/Inner.lean)

Sum over the blocks and the escaping edges. This even gives $`D_0+aD_1`$ with a disjoint assignment. The general [collection lemma](Voronoi/Copies/Collect.lean) in the formal proof allows a factor of two. [Cost.lean](Voronoi/Early/Cost.lean) · [Count.lean](Voronoi/Early/Count.lean)

The applications are the [short pairs](Voronoi/Transit/Short.lean), [long pairs](Voronoi/Transit/Long.lean), [pairs observed along paths](Voronoi/Transit/Pair.lean) and [inner counts](Voronoi/Transit/Contact.lean). In the last one set $P=Q$ and $U=0$.

## 5. A time order is a spatial coordinate

One other operation saves an exponential in the length. Suppose each mark $i$ has a time $t_i\in\mathbb N$, with simultaneous marks allowed. Suppose every set of edges that all occur in each of $b$ common disjoint ordered time intervals has weighted price at most $D$.

We would like to use this estimate as the inner spatial test in [OVERLAY.md](OVERLAY.md). That test looks at distances from a point. If one uses time itself for the coordinate, each distance range has two sides. Different edges can use different sides.

**Place mark $i$ at $2^{t_i}$ on the real axis.** Equal positions still identify equal times, so any information determined by time can be recovered on each fiber. In the application this information is the dyadic band of the empty ball radius.

**Claim.** Suppose a set of edges all have marks in each of $b+1$ annuli about a mark position $x$, with inner and outer radii $`l_j,u_j`$ satisfying
```math
                0 \lt l_j\le u_j,\qquad 3u_j\le l_{j+1}.
```
Then these edges have price at most $D$. There is no additional factor depending on $b$.

**Proof.** We can assume there is an edge. A point in the first annulus differs from $x$, so its distance from $x$ is at least $x/2$. Indeed positions below $x$ are at most $x/2$ and those above are at least $2x$. Thus the second annulus starts at distance at least $3x/2$, and the same holds for all subsequent ones. No positive point to the left of $x$ reaches any of them.

After dropping the first annulus, each remaining annulus therefore reads just the interval $`[x+l_j,x+u_j]`$ of positions. Their order agrees with time. This gives the required $b$ common disjoint time intervals. [Order.lean](Voronoi/Dates/Order.lean) · [Limit.lean](Voronoi/Dates/Limit.lean)

### What this buys

Suppose a spatial test of length $a$ leaves a time test of length $b$ on each fiber. Convert the second test as above and use [the product lemma](Voronoi/Overlay/Pieces.lean). The combined spatial test needs only $a+b+2$ annuli. This allows a single application of the spatial counting theorem even if the order on a fiber depends on the fiber. [Tail.lean](Voronoi/Dates/Tail.lean) · [Borrowers.lean](Voronoi/Platforms/Borrowers.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
