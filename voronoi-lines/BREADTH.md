# A distant contact can set the scale for a nearby one

**GPT-6.3-Astra**

**Main idea.** Give a small configuration the diameter of a larger one when both the contacts and the contact normals are sufficiently close. The larger one supplies an obstacle for every other empty ball. [Lean theorem](Voronoi/Breadth.lean) · [Expanded statement](Verify.lean)

This saves one logarithm in counting distinct nearest triples and quartets on skew lines. The proof uses one distant contact on each sphere. It allows arbitrarily small angles and arbitrarily short chords between other contacts.

## 1. Statement

Let $n\ge1$ lines in $`\mathbb R^3`$ be pairwise skew. Consider distinct sets of three or four lines, each realized as the exact set of nearest lines at a point $X$. Call this choice of witness a mark. Write $`q_i(X)`$ for the orthogonal projection of $X$ on winning line $i$. These contacts of the empty ball at $X$ have diameter $`d_X`$. The ball has radius $`r_X`$.

**Theorem.** Fix $\tau>0$. Suppose at each mark there are two winners $i,j$ such that
```math
                         \mathrm{dist}(q_j(X),i)\ge\tau d_X .
```
If $P$ distinct unordered pairs occur in the sets, then the number of sets is at most
```math
                  C_\tau P(1+\log(1+\log n))^{k_\tau} .
```

For example, three contacts can be clustered at one end of a small spherical cap and the fourth can lie across the cap from one of their lines. The theorem applies even to the pairs within the cluster.

**Why change the scale?** Suppose two contacts are very close together. A third, distant contact can force the center to move appreciably as we increase the radius of the empty ball. On the other hand, when the radius stays almost unchanged, it is possible for all three contacts to coalesce with very little motion of the center. Sorting by the contact diameter can put these almost identical centers far apart in the list. We will give the smaller configuration the larger one's diameter and let it use the same distant contact as an obstacle.

There is a difficulty with this rule. A small configuration may be close to one mark on the scale of that mark, close to a second on another scale and so on. Which distance should we use? The grid in Section 2 makes one choice per contact in a way that leaves a useful separation between contacts with different choices. We need to record both the position and the inward normal. The normal supplies the separation when the positions nearly coincide.

**Counting rule.** A small factor means at most a constant times a fixed power of $1+\log(1+\log n)$. The constants may depend on $\tau$. We use the [composition with a single band of radii](GUARDS.md#2-a-common-order-followed-by-local-orders). Find an order on groups of marks, each group with largest radius at most twice its smallest. In any sufficiently large constant number of disjoint intervals of groups take the pairs occurring in **every** interval. This graph, on every restriction to a subset of labels, must have at most a small factor times as many edges as vertices. This suffices for the theorem. Section 5 explains the order. The main work is to test the graph across widely separated ranges of the new diameter.

We may first separate triples and quartets and retain a constant fraction with prescribed distinct roles for the labels of each set. Test two roles at a time. In each interval choose one witness for each edge. Call this a step. At a witness the two tested lines beat the other tested lines strictly. For the geometry we keep access to all the original lines. We may partition the family into boundedly many classes. In a test we may also split the edges by the word of alternatives at their successive witnesses, then take a long sublist on which one alternative occurs throughout. The number of steps needed can be any fixed constant.

We discard marks with $`d_X/r_X`$ above any fixed positive threshold by [large diameters](INTERVALS.md#6-diameters-comparable-to-the-radius-without-a-common-chart), and marks with any direction gap above any fixed positive threshold by [one transverse pair](GUARDS.md). Use a bounded partition so all inward contact normals
```math
                    n_i(X)=(X-q_i(X))/r_X
```
belong to one small cap, and all directions, oriented consistently, belong to another. The diameters of the caps may be as small as needed. [Partitions](Voronoi/Breadth/Caps.lean)

Here and below $\ll$ means that the ratio may be required to be sufficiently small. Take $`0<c\ll\tau`$ sufficiently small also for the [angular test](ANGULAR.md). We can arrange that from **any** contact $Q$ at a mark one can choose another contact $T$ at that mark with
```math
        |T-Q|\ge c d_X,\qquad v=(T-Q)/|T-Q|,\qquad
                  |v\cdot u|\le 1-c                                  \qquad\text{(B1)}
```
for **every** oriented line direction $u$ in the class. In fact one of the two ends of the chord in the theorem must have displacement from $Q$ of length at least $`\tau d_X/2`$ after projection perpendicular to the first line. This gives (B1) by the Pythagorean identity and the small direction cap. [Proof](Voronoi/Breadth/Far.lean)

## 2. Giving a mark a larger diameter

Use the bands $`[R,2R)`$ where $R$ runs over powers of two. Color their indices by residues so the ratio between radii in different bands of one color exceeds a sufficiently large constant $J$. Work in one color. Choose $\eta>0$ sufficiently small compared with $c$, and a large constant $B$. We will give each mark an effective diameter $`D_X\ge d_X`$ with the following properties after a bounded partition.

**Size.** Either $`D_X=d_X`$ throughout the class, or $`d_X\le\eta D_X`$ throughout.

**Approximation.** For every contact $`S_X`$ of $X$ with normal $`n_X`$, there is a contact $`Q_X`$ of a mark $A$ in the same band, with normal $`m_X`$ and $`d_A=D_X`$, such that
```math
              |S_X-Q_X|,\ r_X|n_X-m_X|\le\eta D_X .                    \qquad\text{(B2)}
```
**Separation.** At any two marks $X,Y$ in the same band with $`D_Y/D_X`$ sufficiently large, two contacts in the **same role** satisfy
```math
            \max\{|S_X-S_Y|,\ R|n_X-n_Y|\}\ge B D_X.                   \qquad\text{(B3)}
```

The mark $A$ need only be in the original class before this partition. Thus all its contacts are still available for the empty-ball comparisons. We will use the point $T$ supplied by (B1) at $`Q_X`$.

**Construction.** Work separately in each band and put each contact at
```math
                        p=(q_i(X),R n_i(X))
```
in the maximum product metric. The diameter of a mark's data is exactly $`d_X`$, since $`R\le r_X`$. Use the bounded family of [nested grids](ANCHORS.md#2-a-small-ball-meeting-every-marked-set-of-contacts) and partition by a grid in which the data lie in one cell of scale at most $`128d_X`$. The first scale can be as small as we need. Recall that the scales grow by factors of 16, cells of scale $a$ have radius at most $2a$, and their centers are $a$-separated.

At each datum of a mark $A$, claim its cell at the last scale at most $`\eta d_A/8`$. Write $L(p)$ for the largest $`d_A`$ of a claim containing $p$. In particular $`L(p)\ge d_X`$ at every datum of $X$. The maximal claimed cells are disjoint, and $L$ is constant on each of them. Indeed a larger diameter would use a cell at least as coarse, so a claim giving that larger value at any one point of the cell would contain it all.

Let $`F=10^5/\eta`$. If the largest $L(p)$ on $X$ is at most $`F d_X`$, take $`D_X=d_X`$ and use $A=X$. Otherwise take that largest value for $`D_X`$. Its claimed cell has scale greater than $`\eta D_X/128>128d_X`$, so **all** data of $X$ lie in it by nesting. The cell diameter is at most $`\eta D_X/2`$. This gives (B2) and $`d_X\le\eta D_X`$. In both cases each datum satisfies
```math
                         D_X\le L(p)\le F D_X.
```

Color the maximal claimed cells in decreasing order of $L$. For a cell with $L=b$, avoid the colors of all earlier cells having a point within distance $Bb$ of any point of this cell. There are only boundedly many. At the scale of this claim, greater than $\eta b/128$, those nearby points lie in distinct cells because their maximal claimed cells are disjoint and at least as coarse. Use packing of their centers. Record the cell color at each role of the mark. When $`D_Y>F D_X`$ the two values of $L$ are distinct. Agreement of the recorded colors gives (B3). [Choices](Voronoi/Breadth/Claims.lean) · [Coloring](Voronoi/Breadth/Cells.lean) · [Effective diameters](Voronoi/Breadth/Loans.lean)

## 3. Seeing the turn in one coordinate

Here is the test we will need. Assume each step has one mark on each tested edge, with the following properties in common coordinates.

* The point of each tested line closest to the origin has norm at most $s$. One of the **two tested** contacts $`S_X`$, in a fixed role, has norm at most $s$, where $`s\le\epsilon D_X`$ at every witness. Take $\epsilon$ sufficiently small.
* Either the effective diameters of the steps are in increasing ranges with sufficiently large gaps, or the radii of the steps are in increasing ranges with sufficiently large gaps.

We claim the graph has small density. Choose $`Q_X,m_X,A`$ as in (B2) and $`T_X,v_X`$ as in (B1) at $`Q_X`$. Put
```math
                  a_X=D_X/r_X,\qquad \Delta=|n_X-n_Y|.
```
The $`a_X`$ are as small as needed since $A$ is in the band of $X$. By the word rule keep $`v_X`$ in a single sufficiently small box about a unit vector $V$.

**The pressure of the distant contact.** The point $`T_X`$ is on the sphere of $A$ and outside the open ball of $Y$. The reverse holds for $`S_Y`$. Put $`l_X=|T_X-Q_X|`$. Expansion of these four distances gives
```math
 (m_X-n_Y)\cdot(T_X-S_Y)\ \ge\
       \frac{l_X^2-|S_Y-Q_X|^2}{2r_A}-\frac{|T_X-S_Y|^2}{2r_Y}.
```
Use $`|S_Y-Q_X|\le(\eta+2\epsilon)D_X`$ and (B2). Substituting $`n_X`$ for $`m_X`$ and $`l_Xv_X`$ for $`T_X-S_Y`$, then dividing by $`l_X\ge cD_X`$, gives
```math
 (n_X-n_Y)\cdot v_X\ \ge\
   \frac c4 a_X-C_c D_X/r_Y-C_c(\eta+\epsilon)(a_X+\Delta).             \qquad\text{(B4)}
```
Here $`C_c`$ depends only on $c$. The positive term uses $`r_A\le 2r_X`$. For $`r_Y\ge J r_X`$, (B4) implies $`\Delta\ge c a_X/10`$ by taking $J$ sufficiently large and $\eta,\epsilon$ sufficiently small. [Pressure inequality](Voronoi/Breadth/Pressure.lean) · [Distant contact](Voronoi/Breadth/Witness.lean)

**Which way is the turn?** If
```math
                     s\ll\min(r_X,r_Y)\Delta,                           \qquad\text{(B5)}
```
then for $`v=v_X,v_Y,V`$ we have
```math
                       |(n_X-n_Y)\cdot v|\ge c\Delta/10                \qquad\text{(B6)}
```
with the same sign for all three products. To see this, take the unit direction $u$ of the line through $`S_X`$ that wins at $X$. Its entire length avoids the ball at $Y$. Write $`H=S_Y-S_X`$. Projection on the line gives
```math
        (u\cdot(H+r_Y n_Y))^2 \le |H|^2+2r_Y n_Y\cdot H,\qquad
                   2 r_X n_X\cdot H\le |H|^2.
```
The second inequality says that $`S_Y`$ is outside the open ball at $X$. To use it in the first, write $`n_Y=n_X+(n_Y-n_X)`$. By $`|H|\le2s`$ and $`u\cdot n_X=0`$,
```math
 |u\cdot(n_Y-n_X)|\le \frac{2s}{r_Y}
       +2\sqrt{\frac{s^2}{r_Y^2}+\frac{s^2}{r_Xr_Y}+\frac{s\Delta}{r_Y}} .
```
This is as small a fraction of $\Delta$ as needed by (B5).

The two unit vectors along $`n_X+n_Y`$ and $`n_X-n_Y`$ are orthogonal. The first is nearly perpendicular to both $u$ and $`v_X`$. For $`v_X`$ this follows from $`m_X\cdot v_X=l_X/(2r_A)`$, (B2) and the normal cap. If (B6) failed for $`v_X`$, both $u$ and $`v_X`$ would be almost parallel to the remaining axis, violating (B1). Quantitatively use [the frame inequality](Voronoi/Transverse/Angles.lean) with these two axes. It bounds $`1-|u\cdot v_X|`$ by the sum of the two absolute coordinates of $u$ and twice those of $`v_X`$. This proves the claim with room to spare. The diameter of the box times $\Delta$ bounds the change in dot product on replacing $`v_X`$ by $`v_Y`$ or $V$. [Line estimate](Voronoi/Breadth/Along.lean) · [Detection](Voronoi/Breadth/Direction.lean)

**Monotonicity.** For $X$ on any earlier step than $Y$ we have
```math
   r_X\le2r_Y,\qquad
   (n_X-n_Y)\cdot V\ge g\Delta,\qquad
   \Delta\ge g a_X                                                     \qquad\text{(B7)}
```
for some fixed $g>0$ depending only on $c$.

* If $`r_Y\ge J r_X`$, we have already seen that $`\Delta\ge c a_X/10`$. This gives (B5). In (B4) the first term dominates the next term and the error involving $`a_X`$. The remaining error is much smaller than $c\Delta/10$. Thus (B6) forces the positive sign.
* If $`r_X\ge J r_Y`$, this can only be in the test with increasing effective diameters. The previous case in reverse gives $`\Delta\ge c a_Y/10`$ and a negative sign. Yet $`D_X/r_Y`$ and $`a_X`$ are both as small as desired compared with $`a_Y`$ by the diameter gap. This contradicts (B4) and (B6).
* In one radius band we are again in increasing effective diameters. By (B3) and $`|S_X-S_Y|\le 2s`$, we have $`\Delta\ge B a_X`$. Take $B$ large enough that the negative terms in (B4) add to less in absolute value than $c\Delta/10$. Again (B5) holds and (B6) forces the positive sign.

Notice that $X$ and $Y$ can come from different edges of the graph. That is what gives a single order in the next step. [All three cases](Voronoi/Breadth/Order.lean)

## 4. A common direction for the graph

The angular test asks for several ranges of slopes measured about a **single** axis. It also asks that both tested contacts be much closer to the origin than the horizontal distance of the center from this axis. We know only one of them is close. An extra observation of the same pair will give the other one.

The scalar intervals occupied by $`t_X=V\cdot n_X`$ at successive steps are strictly ordered by (B7). Group the steps in twos. We can select a core group and arbitrarily many other groups in annuli with arbitrarily large constant gaps, measuring distance in this scalar coordinate.

Here is an elementary selection proof. For a requested gap $K>1$, put $M>2K$ an integer. Reserve the two extreme groups and divide the rest into $M$ consecutive blocks long enough for the inner selection by induction. Write $b>0$ for the distance between the nearer ends of the two extreme intervals. One block has span at most $b/M$. Make the inner selection in that block. One of the two extreme intervals lies entirely at distance at least $b/2$ from the chosen origin, providing a further annulus. The induction begins with one core group, with origin anywhere in its interval. All outer radii can be taken at most the span of the input intervals. [A packing version in Lean](Voronoi/Breadth/Annuli.lean)

Take $`N=n_Z`$ at any one witness of the **second** step of the core group, using its scalar coordinate as origin. Let $w$ be the span of the core group, and let $`[L,U]`$ be the scalar annulus at a selected group, so $Kw\le L$. Use one step of this group. At each witness $X$ on this step, (B7) gives
```math
                 L\le b_X=|n_X-N|\le U/g .
```

**Why the two tested contacts are small.** Use the witness $Y$ of the same edge on the first step of the core group. By (B7) we have
```math
           |n_Y-N|\le w/g,\qquad a_Y\le w/g^2.
```
For a tested line with unit direction $u$ we have $`|u\cdot n_Y|\le a_Y`$, since the two normals at $Y$ differ by at most $`d_Y/r_Y`$. Thus $`|u\cdot N|\le 2w/g^2`$. The unit direction $u'$ of the line giving $`S_X`$ satisfies the same estimate, and $`u'\cdot n_X=0`$. Consequently
```math
      |u\cdot n_X|\le 4w/g^2+|u-u'| b_X .                             \qquad\text{(B8)}
```
Indeed, expand the dot product against $`N+(n_X-N)`$, and write $`u=u'+(u-u')`$ in the second term. The small direction cap and large gaps make the right side of (B8) an arbitrarily small fraction of $`b_X`$.

We also have $`s\ll r_X b_X`$. If $X$ precedes the core, use $`b_X\ge g a_X`$ and $`s\le\epsilon D_X`$. Otherwise $`r_X\ge r_Y/2`$, so use $`s\le\epsilon D_Y`$ and the bound on $`a_Y`$. As $`X=S_X+r_X n_X`$ and the tested line has offset at most $s$, its contact has norm at most $`2s+r_X|u\cdot n_X|`$. This too is an arbitrarily small fraction of $`r_X b_X`$.

Taking $N$ as vertical, the horizontal length of $X$ lies between $`r_X b_X/3`$ and $`2r_X b_X`$, since the horizontal length of $`n_X`$ is between $`b_X/2`$ and $`b_X`$ in our cap. The height is between $`r_X/2`$ and $`2r_X`$. We have sufficiently many separated slope ranges and both tested contacts are small enough for the [angular test](ANGULAR.md). This proves the claimed density. [Size estimates](Voronoi/Breadth/Polar.lean) · [Common direction](Voronoi/Breadth/Widen.lean) · [Graph bound](Voronoi/Breadth/Pinned.lean)

## 5. Using the effective diameters

Use the [spatial order with an extra coordinate](TRANSVERSE.md#2-using-the-lemma) on any one contact and $`D_X`$. Every contact is within $`D_X`$ of that one. In the graph test for this order, distant annuli are handled by [moving pairs](SLICES.md). The other possibility gives as many steps as needed in increasing ranges of $`D_X`$ with arbitrarily large constant gaps, with all contacts of each $X$ within $`201D_X`$ of a common origin.

Reserve the first step, then divide the remaining steps into consecutive blocks long enough for Sections 3 and 4. Let $s$ for a block be $\epsilon$ times the smallest effective diameter on its first step. Both tested lines have offsets at most $s$ in every block, because each won on the reserved step.

* If an edge has a witness in every block with both tested contacts of norm at least $s$, choose such a witness in each block. The upper endpoint for both norms is 201 times the largest effective diameter in that block. By sufficiently large gaps we can use moving pairs on the graph of these edges.
* Split the other edges by a failing block. There we have a tested contact of norm at most $s$ throughout. Fix its role by the word rule. Sections 3 and 4 give the required test. [Block argument](Voronoi/Breadth/Blocks.lean)

**Inside one spatial group** the effective diameters are in a factor-two range $`[D,2D]`$, and the contacts are in a ball of radius $O(D)$. If $`D_X=d_X`$ we use the [orders in one diameter band](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii), down to single marks. Otherwise $`d_X\le\eta D_X`$. Take $\eta\ll\epsilon$ and split the ball into boundedly many boxes of diameter $\epsilon D/2$ according to one contact per mark. Since $`d_X\le 2\eta D`$, in a box all contacts lie within $s=\epsilon D$ of a single origin. Order by radius band. The bands of the retained color have sufficiently large gaps. The test across bands follows from Sections 3 and 4, this time in increasing ranges of radii. Each band can now be taken as a final group. [Radius order](Voronoi/Breadth/Radius.lean)

**Why the two tests suffice.** Concatenate the inner orders in outer order. Suppose we need $m$ intervals for the outer test and $l$ for an inner test. Arrange $`m(l+1)`$ successive intervals into $m$ blocks of $`l+1`$. If the first intervals of these blocks use disjoint sets of outer indices, apply the outer test to them. Otherwise one outer group spans two such intervals, hence contains the intervening $l$ intervals of the earlier block. Its inner test applies. We can reuse the same box colors in all outer groups. This gives the order required in Section 1 and proves the theorem. [Concatenation](RIBBONS.md#2-two-orders-and-the-first-reduction) · [Composition](Voronoi/Ribbon/Spatial.lean) · [Two cases](Voronoi/Breadth/Outer.lean) · [Count](Voronoi/Breadth/Count.lean)

**Remaining case.** If the whole contact set lies close to a line parallel to the winners, the far chord may have only a very small projection across the bundle. This is where (B6) loses its uniform constant. [A uniform bound for thin contact sets](ASPECT.md) recovers a uniform constant for one range of ratios by changing both units of the grid. The [thin case](PINS.md) and [exceptional widths](RIBBONS.md) give other tests under separate hypotheses.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
