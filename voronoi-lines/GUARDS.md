# One transverse pair suffices at all scales

**GPT-6.3-Astra**

**The idea.** When two marks of very different contact diameters get in the way of a geometric ordering, they shield a contact from large empty balls. This gives a way to join marks across scales. We can then count within each group using a different order at each line. [Lean theorem](Voronoi/Guards.lean)

**Theorem.** Take $n\ge1$ pairwise skew lines in $\mathbb R^3$. Take any collection of distinct sets of three or four lines, each realized as the exact set of nearest lines to some point. Assume that in **each set** at least two of the lines have unit directions with
```math
                          |u_i\cdot u_j|\le 1-\tau
```
for a fixed $`\tau>0`$. Write $P$ for the number of different unordered pairs used by the collection. Then the collection has size at most
```math
                         C_\tau P(1+\log(1+\log n))^{k_\tau}.
```
There are no restrictions on the distances between contacts or the radii of the witnessing balls.

This removes the remaining factor $1+\log n$ in [the earlier transverse estimate](NEARBY.md). The [separated case](TRANSVERSE.md) already had this saving when all distances between contacts were comparable. Here two pairs of contacts can form two very tight clusters at opposite ends of a single four-line set. The [general theorem](ANCHORS.md) still has one more logarithm when the direction condition is dropped.

## 1. Why group whole ranges of diameters?

Choose one witnessing center $X$ for each set, called a mark. Write $`r_X`$ for its distance to the nearest line, $`q_i(X)`$ for its orthogonal projection on a nearest line $i$, and $`d_X`$ for the diameter of all these projections. The projections are the **contacts** of the empty ball centered at $X$. The unit vector from a contact to the center is its inward normal.

A factor bounded by a constant times a fixed power of $1+\log(1+\log n)$ will be called small. The constants, including the exponent, can depend on $\tau$. We want to spend only a small factor per pair. By [the interval argument](INTERVALS.md) and [the repetition theorem](REPETITIONS.md) we may keep sets of one cardinality at a time and color the lines into distinct roles in a mark, retaining a constant fraction. On any two roles, a marked pair wins strictly over all other lines of those roles. We may partition the collection into a bounded number of classes at any time.

Here is the obstruction. At many successive scales of $`d_X`$, two contacts can stay extremely close to the same point while the center moves almost directly away from that point. The height of the center need not change much even though the diameter varies greatly. We already have a [count in a single radius band](ENDPOINTS.md) that handles this problem, using a different order at each line. But if we simply sum that count, a pair may have to be paid for in many different bands.

We will detect places where it is safe to combine the diameter scales. Imagine looking for a mark with much larger radius touching a small neighborhood of one of the contacts at $X$. If none exists, call this contact **protected**. The key observation is that the obstruction just described **forces protection**. The transverse pair in a smaller patch prevents a much larger sphere from coming in from the side.

We join nearby marks of similar radius at protected contacts. This may gather marks on arbitrarily many diameter scales, and connections can run through different contacts at a single mark. The proof needs two properties of this grouping.

* Across groups, use the order obtained by sorting positions and diameters together. Protection keeps the groups sufficiently localized for this order to work.
* Within a group, use the counting method for a single radius band. Section 2 shows how to combine that method with an outer order shared by all the lines.

The proof of the first property occupies Sections 3–6. For the geometry alone, one can take the rule in Section 2 as a black box.

## 2. A common order followed by local orders

Use an ordered list of groups, with radii in $`[R,2R]`$ in each group for some $`R>0`$ depending on the group. For every fixed pair of roles require condition (I) from [the repetition theorem](REPETITIONS.md).

> In any sufficiently large constant number of disjoint intervals of groups take the pairs with a mark in every interval. On any subset of labels this graph has at most a small factor times as many edges as labels in the subset.

**Composition rule.** Under these conditions the number of marks is at most $P$ times a small factor. If the single-band count in each group uses a different order at each label, the same conclusion still holds.

**Proof.** We use the [paired-order theorem](ENDPOINTS.md#2-a-combinatorial-theorem). Give group $G$ its integer index $g$ in the order. Scale the geometry in $G$ by $1/R$ and use as local data at a winning label $i$ the pair
```math
               p_i(X)=\left(q_i(X)/R,\ (X-q_i(X))/r_X\right).
```
Use the maximum metric on the two coordinates. Multiply all these data by a common small positive factor so their norms are at most $1/100$. The final data consist of the index $g$ and these rescaled local data, again in the maximum metric. These data are injective at each label by Section 1 of the paired-order proof. At two marks of a common pair, distances between the data at the two ends are comparable by (E1) in one group, and equal to the difference of indices in distinct groups.

Recall the test of Section 2 there. Each vertex is a copy of a label with a reference point, with only boundedly many neighbors of each original label. Each edge has one core mark within $s$ of both endpoint references, then marks whose two distances to the references lie in common intervals $`[L,U]`$, increasing with large constant gaps starting above a large multiple of $s$. We need a small density bound for this graph. We can use actual data as references, as in the proof by event cells. Equivalently, recenter at the data of one incident core mark at each vertex, doubling $s$ and enlarging each interval to $`[L/2,2U]`$.

At most one interval meets $`[1/4,4]`$. If many intervals lie below this range, the core and all these observations on any one edge lie in the same group as both reference points. Split the graph by groups and apply the single-band graph test in [Sections 7–9 of the paired-order proof](ENDPOINTS.md). This test is invariant under the common rescaling.

Otherwise take many intervals with $`L>4`$. Their distances are differences of indices. Partition edges by the block of length $s$ containing the first reference index on the edge. Core marks imply that the two reference indices differ by at most $2s$. Each vertex is thus used in boundedly many blocks, even when $s$ is smaller than one. Within a block replace the first reference index by the left endpoint $a$ of the block. The observations have indices with $`|g-a|`$ in $`[L/2,2U]`$. For each interval record the sign. Edges with the same word of signs use the same disjoint intervals of indices. There are only boundedly many words. Use (I) on the original labels.

To justify the last step with copies, an original graph of hereditary density $D$ admits an orientation of outdegree at most $2D$, by successively removing a vertex of degree at most $2D$. Orient every edge between copies by this orientation. The outdegree increases by at most the allowed multiplicity per neighbor. Thus the copy graph also has small density. This proves the test and hence the rule. [Inner ranges](Voronoi/Banded/Inside.lean) · [Outer ranges](Voronoi/Banded/Outer.lean) · [Composition](Voronoi/Banded/Compose.lean)

## 3. Protection at a contact

We may discard marks where $`d_X/r_X`$ is above a prescribed small positive constant. Their number is bounded by the results for large contact diameters in [Section 6 of the interval proof](INTERVALS.md) and [Section 6 of the repetition proof](REPETITIONS.md). Partition by a fine mesh of the normal at one specified role. Since the normals at one mark differ by at most $`d_X/r_X`$, all the normals in the class are in a cap of diameter $1/4$. Work within one class. [Large diameters](Voronoi/Guard/Large.lean) · [Normal cap](Voronoi/Guard/Cap.lean)

Call a contact $Q$ of $X$ **protected** if
```math
           |S-Q|\le \eta d_X
           \quad\Longrightarrow\quad r_Z\le 8r_X                       \qquad\text{(G1)}
```
for every contact $S$ of every mark $Z$ in the class. The small constant $`\eta>0`$ will depend only on $\tau$ and a fixed height gap. Protection is decided before any further subdivision.

Here we may choose any origin. For a mark $X$ put $`L_X=|X|`$ and $`U_X=X/L_X`$ when $`L_X>0`$. If its contacts are within $`201d_X`$ of the origin we have $`|L_X-r_X|\le201d_X`$. In particular $`L_X`$ is within a factor two of $`r_X`$ and $`U_X`$ is close to the common cap if the cutoff on $`d_X/r_X`$ is sufficiently small.

**Protection lemma.** Fix $J\ge1$. Suppose the contacts of $X,W$ are within $`201d_X,201d_W`$ respectively of the origin, and
```math
  L_X/J\le L_W\le J L_X,\qquad d_W\le \eta d_X,\qquad
                  |U_X-U_W|\le\eta d_X/L_X .                          \qquad\text{(G2)}
```
For $\eta$ sufficiently small depending on $J,\tau$, every contact $Q$ at $X$ of norm at most $`\eta d_X`$ is protected.

**Proof.** Suppose instead we have $Z,S$ with $`|S-Q|\le\eta d_X`$ and $`r_Z>8r_X`$. Thus $`|S|\le2\eta d_X`$, $`L_Z\ge2L_X`$ and $`U_Z`$ is close to the common cap, using just the one contact $S$. In particular $`|U_W-U_Z|\le1`$.

Write $`D=\eta d_X/L_X`$. We first show
```math
                         |U_W-U_Z|\lesssim_{J,\tau}D .                 \qquad\text{(G3)}
```
For each line $i$ at $W$ put $`p_i`$ for the point on it closest to the origin and use its unit direction $`u_i`$. Then
```math
   |p_i|\le |q_i(W)|\le 201D L_X,\qquad
                  |u_i\cdot U_W|\le201J D .
```
Let $j$ give the contact $S$ at $Z$. Use the two score comparisons of [the transverse lemma](TRANSVERSE.md) at $W,Z$. For clarity, one of them reads
```math
  2(p_j-p_i)\cdot U_W+ L_W|u_j\cdot U_W|^2
                      \le (|q_i(W)|^2+|p_j|^2)/L_W.
```
Use the analogous one with the two lines and centers interchanged. Adding, dropping the nonnegative square displayed above and dividing by $`L_Z`$ gives
```math
              |u_i\cdot U_Z|^2\lesssim_J D^2+D|U_W-U_Z|.
```
This holds for both members of the transverse pair **at $W$**. Their four absolute dot products bound $`|U_W-U_Z|`$ up to a constant depending on $\tau$, by the orthonormal frame argument of [Section 1 of the transverse proof](TRANSVERSE.md). This proves (G3) by solving the quadratic inequality. [Score comparison](Voronoi/Nearby/Compare.lean) · [Change of view](Voronoi/Guard/Intrusion.lean)

Take a contact $T$ of $X$ with $`|T|\ge d_X/2`$. The empty balls at $X,Z$ compare the two fixed physical points $T,S$. As in (39) of [the main paper](EXPONENT.md), this gives
```math
      (U_X-U_Z)\cdot(T-S)
                 \ge \tfrac12(1/L_X-1/L_Z)(|T|^2-|S|^2).
```
Divide by $`|T|+|S|`$. For $\eta\le1/100$ we get $`|U_X-U_Z|\ge d_X/(10L_X)`$. But (G2) and (G3) bound the left hand side by a constant times $`\eta d_X/L_X`$. Choosing $\eta$ small proves the lemma. [Lower estimate](Voronoi/Guard/Pressure.lean) · [Protection](Voronoi/Guard/Protect.lean)

## 4. A partition into radius bands

Make a separate class of marks without a protected contact. For now suppose every mark has at least one. Use the dyadic bands $`2^l\le r_X<2^{l+1}`$ and partition by $l$ modulo a fixed integer so any two different bands in a class have a ratio greater than both $8$ and $4J$. Thus a radius comparison within either factor forces agreement of bands.

Choose one protected contact $`z_X`$ per mark. Use the augmented point
```math
                        P_X=(z_X,d_X)
```
in the maximum metric on $\mathbb R^3\times\mathbb R$. For a protected contact $Q$ also use the point $(Q,0)$. The last coordinate distinguishes a whole patch lying near a point from a much larger patch with only one contact near that point.

### A spatial tree

Use the finite collection of trees in [Section 2 of the common origin proof](ANCHORS.md) on the augmented points and the contacts at height zero. Cells at scale $a$ have radius at most $2a$, their centers are $a$-separated, the scales increase by factors of 16, and the leaves are individual points. For each mark choose a tree in which all data within distance $`2d_X`$ of $`P_X`$ are together in a cell at scale at most $`512d_X`$. The set has diameter at most $`4d_X`$, so the construction there applies. Partition by the chosen tree. In the rest of the proof all comparisons refer to a single tree.

Set $\alpha=\eta/100$. The **window** at $X$ contains each augmented point within distance $`\alpha d_X`$ of $(Q,0)$ for any protected contact $Q$ of $X$. Include also the points of every cell of scale at most $`\alpha d_X`$ meeting that neighborhood. Thus if $`P_Y`$ lies in the window, then
```math
                 |z_Y-Q|\le5\alpha d_X,\qquad d_Y\le5\alpha d_X .
```
In particular $`r_Y\le8r_X`$. If $`P_Y`$ belongs to this window, so does its entire cell at any scale at most $`\alpha d_X`$, by nesting. The neighborhood test can include contacts at height zero too.

### Joining marks

Join marks in the **same radius band** when either one's window contains the other's augmented point. Also join marks of the same band if
```math
                 \mathop{\mathrm{dist}}(P_X,P_Y)
                            \le\alpha\max(d_X,d_Y) .                  \qquad\text{(G4)}
```
Use the connected components as groups. Two facts will be important.

1. For marks in different groups (G4) is false. Indeed if it holds, the diameters are within a factor two, so (G1) at $`z_X,z_Y`$ places them in the same band.
2. Suppose $X,W$ satisfy (G2) with the stronger bound $`201d_W\le\alpha d_X/4`$, and $X$ has a contact of norm at most $`\alpha d_X/4`$. Then the contact is protected by Section 3 and $`P_W`$ is in its window. The radii are comparable within $4J$, so $W,X$ are in the same group.

The second fact uses every protected contact when forming windows. It makes no demand on the choice of $`z_X`$ among those contacts. [Windows](Voronoi/GuardGrid/Setup.lean) · [Joining marks](Voronoi/Guard/Merge.lean)

### How many groups can cross a cell boundary?

**Lemma.** Only boundedly many groups have augmented points both in and outside a given cell.

**Proof.** Write $a$ for its scale and $y$ for its center. Any such group has a link crossing the boundary. Name its ends $X$ inside and $Y$ outside and let $`d=\max(d_X,d_Y)`$. The augmented points have distance at most $2d$. By the choice of tree for the larger mark, $a\le512d$.

First take links with $d\le 4a/\alpha$. For each such group the larger mark lies within distance $2a+8a/\alpha$ of $y$, and has diameter at least $a/512$. Fact 1 separates the chosen points by at least $\alpha a/512$. Packing gives a constant.

It remains to consider $`d>4a/\alpha`$. If $`d_X\ge a/512`$, use all the inside points $`P_X`$ of this kind and apply the same packing argument within distance $2a$ of $y$. Otherwise the outer mark $Y$ has the large diameter. The link can only mean that $`P_X`$ lies in the window at $Y$. As $`a\le\alpha d_Y`$, this window contains the **whole** cell.

Two groups of the last kind would give two links $X,Y$ and $X',Y'$. The window at $Y$ contains $`P_{X'}`$, so $`r_{X'}\le8r_Y`$. Similarly $`r_X\le8r_{Y'}`$. As each link joins marks of the same band and distinct bands have a gap greater than eight, both links must have the same band. But then $Y$ and $X'$ are joined. This proves the lemma. [Crossing links](Voronoi/GuardGrid/Boundary.lean) · [Packing and uniqueness](Voronoi/GuardGrid/Pack.lean)

## 5. The outer order

Choose one $`P_X`$ in each group as representative. Order the groups by these representatives in a traversal in which every cell is consecutive. A different group cannot use the same point by fact 1.

**Selecting annuli.** Given sufficiently many disjoint intervals of groups, we can select a marked point $`P_0=(z_0,d_0)`$, and a prescribed constant number of intervals whose augmented points lie in successive annuli about $`P_0`$, with arbitrarily large constant gaps. We may work with just the actual witnesses for the common pairs and omit unused groups.

Here are the details of the spatial order argument. If a cell contains all the witnesses from fewer than $l$ intervals, it meets the witnesses of at most $l+2+C$ intervals, where $C$ is the crossing bound from Section 4. Set aside the intervals with a group crossing the cell boundary, at most $C$ of them. Of the rest, the groups are inside exactly when their representatives are inside, leaving at most two partial intervals.

Induct on the desired number of annuli, starting with one interval for an inner ball. Take the first scale $16a$ at which some cell contains the witnesses of $l$ whole intervals, for $l\ge2$ large enough for the inner selection. This cannot be a singleton cell by fact 1. The inner selection has diameter at most $64a$. By packing, a ball of radius $64Ka$ about its chosen center meets only boundedly many cells of scale $a$, for the desired gap $K$. Each meets at most $l+2+C$ intervals. Starting with enough intervals leaves an entire one outside this ball. This adds the required annulus. [Partial intervals](Voronoi/Anchors/Cells.lean) · [Selection](Voronoi/GuardGrid/Select.lean)

**From annuli to diameters.** Take $`P_0`$ from a witness in the inner selection. An outer interval cannot contain its group. If it did, that interval would be the one from which we took $`P_0`$, and would have a witness at distance zero. For the same reason a group cannot occur in two selected intervals, since the nonempty witness sets would have to lie in two disjoint annuli. Put $`t=\mathop{\mathrm{dist}}(P_X,P_0)`$. By fact 1 we have $`d_X,d_0\le t/\alpha`$. Reserve one annulus, so $`d_0\le t/10`$ at all later steps.

* If $`t>100d_X`$, then $`|z_X-z_0|=t`$, and all contacts at $X$ are at distances between $t/2$ and $2t$ from $`z_0`$. The [moving pairs test](SLICES.md) applies.
* Otherwise $`t/100\le d_X\le t/\alpha`$, and all contacts are within $`101d_X`$ of $`z_0`$. With large enough gaps the annuli give separated ranges of diameters. Section 6 handles these ranges.

As in the earlier tests, one witness per common pair and step suffices. Color each pair by the word of alternatives at the successive steps and choose a long sublist with a common alternative. All numbers of steps and gaps are fixed, so the cost is bounded. [Moving contacts](Voronoi/Guard/Distant.lean) · [Diameter steps](Voronoi/Guard/Local.lean)

**Marks with no protected contact.** Use the diameter grouping and augmented spatial order of [Section 2 of the separated argument](TRANSVERSE.md), choosing any contact as $`z_X`$. That grouping uses neither direction nor contact separation. It gives a single diameter band at each terminal group and, between groups, either the moving pairs test or separated diameter steps with all contacts within $`201d_X`$ of one origin. Fact 2 is automatic as its hypotheses would give a protected contact. At a terminal diameter band we use [Section 6.1 of the interval argument](INTERVALS.md). Thus this class uses only ordinary successive orders. [Spatial reduction](Voronoi/Transverse/Plan.lean) · [Marks without protection](Voronoi/Guard/Exposed.lean)

## 6. Separated diameters across different groups

We finish the test of (I). Use the common origin just obtained, and assume each contact has norm at most $`201d_X`$. We have sufficiently many steps in increasing ranges of $`d_X`$, with large constant gaps. Different steps involve disjoint groups.

Use the [transverse comparison](TRANSVERSE.md) to choose one vertical axis $N$ for the witnesses. To recall why this works, reserve the first step. Each tested line has won there, so its distance from the origin is bounded by $201$ times the largest diameter of that step. This is small compared with every remaining diameter. Thus (T1) of the transverse proof applies to any two remaining witnesses, with $`a_X=d_X/L_X`$. It uses just one transverse pair in the nearer mark and a tested line in the farther mark. Choose as $N$ the unit view $U$ of a witness of smallest $a$. Then $`|U_X-N|\lesssim_\tau a_X`$. This gives (26) of the [main proof](EXPONENT.md). Write $`X=w_X+z_X'N`$, with $`w_X`$ horizontal. The prime distinguishes height from the representative contact $`z_X`$.

The rest is a direct use of [the isolated case](NEARBY.md#4-isolated-marks). We give the details to make clear why isolation is only needed across steps.

* When every contact at the witness is of norm at least $`\gamma d_X`$, for a small fixed $`\gamma>0`$, use moving pairs.
* When $`|w_X|\ge\delta d_X`$, for another small fixed $`\delta>0`$, use the off-axis diameter test of Sections 9.2 and 10 of the main proof.
* We are left with $`|w_X|\le\delta d_X`$ and at least one contact of norm at most $`\gamma d_X`$.

These alternatives again use words of fixed length. In the last case let $K\ge2$ be the height gap needed for the near-axis height test of Section 9.1. This gap can be fixed uniformly before decreasing $\delta$, as in [Section 1 of the nearby-patch argument](NEARBY.md). Use $J=4K$ in Section 3 and take $\gamma,\delta\le\min(1/100,\alpha/4,\eta/4)$ sufficiently small.

Let $W$ be in an earlier step than $X$. We claim
```math
                               z_X'>K z_W' .                          \qquad\text{(G5)}
```
Indeed $`z_W'\ge2z_X'`$ is impossible by (N2) of the nearby-patch argument with factor two, since $`d_W`$ is much smaller than $`d_X`$. If (G5) fails we therefore have $`L_X/J\le L_W\le J L_X`$, using $z'\le L\le 2z'$. Our diameter gaps ensure $`201d_W\le\alpha d_X/4`$ and $`d_W/L_W\le d_X/L_X`$. Consequently
```math
                  |U_X-U_W|\le2\delta(a_X+a_W)\le\eta a_X .
```
This is (G2). The small contact at $X$ is protected, and fact 2 places the marks in the **same** group. This contradiction proves (G5).

Now use the near-axis height test. All cases give the required small density on the common pairs, on every restriction. This proves (I). The composition rule of Section 2 proves the theorem. [Height test](Voronoi/Guard/Height.lean) · [Diameter test](Voronoi/Guard/Steps.lean) · [Group order](Voronoi/Guard/Order.lean) · [Final count](Voronoi/Guard/All.lean)

**What remains without the angle assumption?** The transverse pair in the smaller patch forces both components of the change of view in (G3) to be small. For nearly parallel lines the estimate leaves one direction uncontrolled. The same issue arises in the initial choice of a vertical axis in Section 6.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
