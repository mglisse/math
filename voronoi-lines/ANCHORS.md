# One logarithm for all positions and directions

**GPT-6.3-Astra**

**Refinement of the upper bound.** The [interval proof](INTERVALS.md) groups the contact points to obtain a common origin, then groups their normal vectors to obtain a common axis. Each grouping costs a logarithm. A more careful choice of origin lets us dispense with the second grouping. The [Lean proof](Voronoi/Anchors.lean) treats the three counts together.

**Theorem.** Write $H=1+\log n$. For any $n\ge1$ lines in $\mathbb R^3$, the sum of the numbers of connected features, minimizing-line memberships and ordered closure incidences is at most
```math
                        C n^2 H(1+\log H)^k
```
for absolute constants $`C>0`$ and $k\in\mathbb N$. For any collection of distinct exact triples or quartets of skew lines as in [Section 1 of the main paper](EXPONENT.md), the size of the collection is at most $C P H(1+\log H)^k$, where $P$ counts the different pairs used in it.

**Why should a better origin help?** The contacts of a mark can have very small diameter or very large diameter. If each mark has one contact close to the origin on its own scale, that contact can still be very far away on another mark's scale. We will put one contact of every mark in the same ball, small on **all** the scales in use. The line supplying that contact can vary.

This gives a useful order on the marks. Look from the new origin toward each center. A line seen earlier at a much smaller angle to the vertical must be nearly horizontal. If its present contact is far from the origin, the contact must lie well forward in the horizontal direction of the center. A much later center with a much larger contact diameter would put this same physical point inside its empty ball. The resulting comparison works even for marks with no common label.

## 1. The estimates we will use

At a mark $X$ let $`r_X`$ be the radius of its empty ball, $`q_i(X)`$ the orthogonal projection of $X$ on winning line $i$, and $`d_X`$ the diameter of its marked contacts $`q_i(X)`$. We work with the marks, roles and tests of [the interval proof](INTERVALS.md). We include the marks for [large ties](EXCEPTIONS.md) using the versions of the same tests proved there. All marked contacts are distinct at a mark.

Call a factor small if it is bounded by an absolute fixed power of $1+\log H$ times a constant. By [the repetition theorem](REPETITIONS.md) it suffices to split into $O(H)$ classes and, within each, use a bounded number of successive orders satisfying (I). Here is the criterion we need for an order on groups of marks.

> In sufficiently many disjoint intervals of groups take the pairs occurring in **every** interval. This graph, restricted to any set of labels, must have at most a small factor times the number of labels in the restriction.

We can work with one pair of roles and one witness chosen separately for each pair and interval. A step is one of the chosen intervals with its witnesses. The number of steps needed can be any fixed constant. A bounded partition or a finite choice at each occurrence is allowed. In the latter case split the edges by the word of choices and keep a long sublist with a common choice. All other supporting lines at the witnesses remain available. We say a test succeeds when it gives the stated density bound. We use the following results from the earlier proofs.

1. In a spatial order, enough disjoint intervals yield witnesses in successive annuli with arbitrarily large constant gaps, about a point in the ordered set ([interval proof, Section 4](INTERVALS.md)). Steps in separated ranges of the norms of **both** feet give the [moving pairs test](SLICES.md).
2. A fixed factor range of contact diameters is handled by [Section 6.1 of the interval proof](INTERVALS.md). A positive lower bound on $`d_X/r_X`$ is handled by its Section 6. Neither costs a whole logarithm.
3. With a fixed vertical unit vector $N$ write $`X=w_X+z_X N`$, with $`w_X`$ horizontal. In the notation of (26), suppose the feet and $`w_X`$ are $`O(d_X)`$, $`z_X`$ is comparable to $`r_X`$ and $`d_X/r_X`$ is sufficiently small. In separated ranges of $`\beta_X=|w_X|/z_X`$ the [angular test](ANGULAR.md) applies when $`\beta_X`$ is sufficiently small and both tested feet have norms at most $`\delta |w_X|`$ for an absolute $`\delta>0`$. The latter test itself needs only (9), so also applies when $`|w_X|/d_X`$ is arbitrarily large.
4. Under (26), for $`|w_X|\ge c d_X`$ with fixed $`c>0`$, separated **diameter** steps pass the test by [Sections 9.2 and 10](EXPONENT.md). For $`|w_X|\le c d_X`$ with $c$ sufficiently small and one foot sufficiently small compared with $`d_X`$, separated **height** steps pass by Section 9.1. In one diameter band, separated height steps always pass by Section 7. These are the tests with the [short arc refinement](LOG.md).

### Selecting steps

Suppose each witness carries a positive number. Assume that **every** later number is at least $1/B$ times **every** earlier one, for a constant $B\ge1$. Given $p,q$ and a gap $K\ge1$, we can use the word rule above to reduce to one of two cases.

* There are $p$ steps in increasing ranges separated by the factor $K$.
* There are $q$ steps with all numbers in a single band $`[R,2R]`$.

To see this, color the dyadic bands $`[2^a,2^{a+1})`$ by $a$ modulo a fixed integer large enough that two different bands of the same color have a gap greater than $\max(B,K)$. Use words of colors to retain $p(q+3)$ steps in one color. Band indices cannot decrease from one step to the next.

Divide the retained steps into $p$ blocks of length $q+3$. Compare one value in the second step of each block with one in the last. If their bands agree, all $q$ steps between them are confined to that band. Otherwise every block contains a strict increase. The **first** steps of the blocks then have the required separation, since the increase in each block comes after all values of its first step. Reverse the order for the decreasing version.

[Words of colors](Voronoi/Anchors/Pass.lean) · [Blocks](Voronoi/Anchors/Blocks.lean) · [Selection in either direction](Voronoi/Anchors/Selection.lean)

## 2. A small ball meeting every marked set of contacts

**Grouping lemma.** Given any $`\epsilon>0`$, a single grouping costing $O(H)$ classes and one moving pairs test suffice to pass to groups with a common origin and $`s>0`$ such that at every mark
```math
       \min_i |q_i(X)|\le s,\qquad s\le\epsilon d_X .                    \qquad\text{(A1)}
```
We are allowed also to pass to groups with diameters within fixed factors. The minimum uses the marked contacts. In particular (A1) implies (24) with constant two for $\epsilon\le1$.

### Spatial cells

Form a tree of cells of the marked feet, starting with singletons at a sufficiently fine scale. Scales increase by factors of 16. At scale $a$, cells have radius at most $2a$ and their centers are $a$-separated. We use a bounded number of trees so each mark fits in a cell of scale at most $`128d_X`$ in some tree.

At each new scale $a$, take a maximal $a/8$-separated set of feet. Color it with a fixed number of colors so points of one color are more than $a$ apart, using packing and greedy coloring. Make one tree per color. Extend that color to a maximal $a$-separated set. Map each previous center to a center within $a$ in this set, preferring one of the chosen color within $3a/8$ if available. There is at most one such preferred center. Adding the displacements gives the radius bound.

At the first scale $`a\ge8d_X`$ pick a colored center within $a/8$ of one foot. All previous centers of the feet of this mark in that color's tree are within $`a/8+d_X+2a/16\le 3a/8`$ of this center. Assign the mark to this tree. At sufficiently large scale all feet are together.

### Splitting the tree

For each mark take the subtree joining the leaves of its feet. Retain the paths from these leaves up to the **last** scale at most $`128d_X`$, even if the paths have already merged. The choice of tree makes this subtree connected. To divide a nonempty family, designate one foot per mark. Find the first scale with a cell containing more than half of the designated feet, counting multiplicities. Split at the node of such a cell. On removing this node each component has at most half the designated feet, by the choice of scale.

Collect all marks whose subtrees contain the splitting node in a group there. Each remaining mark is entirely in one component. Recurse on the marks of each such component. This gives $O(1+\log m)=O(H)$ depths for $m\le n^4$ marks. At a node of scale $a$ take its center as origin and $s=2a$. Every mark collected there has a foot within $s$ and $`s\le256d_X`$. Those with $`d_X<s/\epsilon`$ therefore have a fixed range of diameters. The others satisfy (A1).

### Counting across the groups at one depth

Each group's subtrees meet at its splitting node. At a fixed depth their unions for different groups are disjoint, lying in different components of an earlier split. Order the groups by one representative foot each, in a traversal in which every cell is consecutive. **At most one group straddles a given cell**, since its subtree contains the cell node.

Use [the spatial order lemma](INTERVALS.md#4-ordering-a-spatial-set) with **all** feet of a group. If a cell contains fewer than $l$ whole intervals, at most $l+3$ intervals can have any foot in it. There are only two partial intervals of representatives and at most one straddling group.

Induct on the number of annuli, starting with a single interval as core. Let $l$ intervals suffice for the inner selection. Find the first scale with a cell containing $l$ whole intervals. This is above the leaves since a mark has distinct contacts. Write this scale as $16a$. Make the inner selection there, of diameter at most $64a$. The ball of radius $64Ka$ about its chosen center meets at most a constant $D$ cells at scale $a$, by packing. Among more than $D(l+3)$ intervals, one has all feet outside that ball, giving the next annulus with gap $K$. The moving pairs test now proves the lemma.

[Trees with suitable cells](Voronoi/Anchors/Grid.lean) · [Branches](Voronoi/Anchors/Branches.lean) · [Division by depth](Voronoi/Anchors/Divide.lean) · [Simultaneous annuli](Voronoi/Anchors/Choose.lean) · [Spatial test](Voronoi/Anchors/Spatial.lean) · [Small ball](Voronoi/Anchors/Root.lean)

## 3. Use the actual views

Assume (A1). We may take $\epsilon$ as small as needed. Keep only marks with $`r_X/d_X`$ sufficiently large by fact 2. Put
```math
           L_X=|X|,\qquad U_X=X/L_X .
```
Here $`L_X`$ and $`r_X`$ are comparable, since $`|L_X-r_X|\le s`$. Put the views $`U_X`$ in a small cap by a bounded partition. Use a spatial order on the **distinct views**. A final group of identical views satisfies (26), with vertical the common view and $`w_X=0`$. The [orders under (26)](Voronoi/Short/Normals.lean) apply directly there, with no width grouping.

For (I) take enough separated annuli about a unit vector $N$ from this cap. Put $`t_X=|U_X-N|`$ and take $N$ as vertical. Then
```math
    L_X/2\le z_X\le L_X,\qquad
    t_X/2\le |w_X|/L_X\le t_X,\qquad
    t_X/2\le\beta_X\le 2t_X .                                            \qquad\text{(A2)}
```
Indeed $`U_X\cdot N=1-t_X^2/2`$. Thus the steps have separated ranges of the positive numbers $`\beta_X`$. Fix a small $`c>0`$. Split by words into $`|w_X|\ge c d_X`$ and $`|w_X|\le c d_X`$, assigning equality either way. The second case is Section 5.

We will use (26) whenever $`|w_X|`$ is at most a fixed multiple of $`d_X`$. For example $`|X-r_X N|\le 2|w_X|+s`$ by (A2) and the radius estimate above. The other estimates follow as in Section 6.3 of the main paper. No such restriction is required for the angular test.

[Actual views](Voronoi/Anchors/Views.lean) · [Localization](Voronoi/Anchors/Axis.lean) · [Spatial order](Voronoi/Anchors/Bearing.lean)

## 4. A line returning at a larger angle

Assume $`|w_X|\ge c d_X`$. Call a line **returning** at $X$ if it is marked there and also at some $Z$ in this family with $`K\beta_Z<\beta_X`$, for a sufficiently large fixed $K$. Put $`T_X=w_X/|w_X|`$. Use the words of Section 1 to separate two cases.

* Every returning line has contact norm at most $`\delta |w_X|`$, for the constant $\delta$ from the angular test. Reserve the first step. At all subsequent steps both tested labels are returning, since each tested pair occurs in every step. The angular test succeeds. This covers, in particular, all marks with $`|w_X|>2d_X/\delta`$.
* Some returning line $j$ has $`|q_j(X)|\ge\delta |w_X|`$. This implies $`|w_X|\le 2d_X/\delta`$, hence (26). Put the directions $`T_X`$ into sufficiently small mesh boxes and keep one box, again by words. The earlier witness on $j$ need not be in this box. The next lemma explains how to use it.

**Three-mark lemma.** Let $Z$ witness the return of $j$ at $X$ in the second case. Write $`Q=q_j(X)`$. If $Y$ is another mark of this case in the same box as $X$, with $`K\beta_X<\beta_Y`$, then
```math
                   T_X\cdot Q\ge 8\eta d_X,\qquad d_Y\le K d_X .           \qquad\text{(A3)}
```
Here $100\eta=\delta^2c$, $\epsilon\le\eta$ and $K=16/(\eta c)$. We take $c,\delta\le1$ and the box diameter at most $\eta$. The mark $Y$ can be on a different edge with no common label.

**Proof.** Write $p$ for the point on $j$ nearest the origin, $u$ for its unit direction and $`P_z=P\cdot N`$ for the altitude of a point. Put $`V_X=w_X/z_X=\beta_X T_X`$, and similarly at other marks. At $Z$, take a marked contact $S$ of norm at most $s$. Comparing $p$ to $S$ in the score at $Z$ gives
```math
   z_Z(p_z-S_z)\le |w_Z|(|p|+s)+|p|^2/2 .
```
The important estimate is $`|p|^2\le4d_X d_Z`$. Indeed, $p$ is no farther from the origin than the contact of $j$ at **either** mark, so we can use one bound on each factor.

To transfer this bound from the base point to the returning contact, use the tilt estimate
```math
          z_Z |u\cdot N|\le 2d_Z+|w_Z|,
```
which follows from $`|u\cdot Z|\le |q_j(Z)|`$. Since $Q=p+(u\cdot X)u$ and $`|u\cdot X|\le 2d_X`$, addition gives
```math
 z_Z(Q_z-S_z)\le (5|w_Z|+6d_Z)d_X,\qquad
 Q_z-S_z\le (11/c)\beta_Z d_X \le \eta\beta_X d_X .
```
This is the only use of $Z$. Compare the same point $S$ with $Q$ at $X$. We get
```math
 |w_X| T_X\cdot (Q-S)
       \ge (|Q|^2-|S|^2)/2 - \eta |w_X|d_X .
```
The positive term is at least $`25\eta |w_X|d_X`$. Indeed $`|Q|\ge\delta |w_X|\ge\delta c d_X`$, so $`|Q|^2\ge100\eta |w_X|d_X`$ and $`|S|\le|Q|/2`$. This proves the first inequality in (A3) with room to spare.

Take a marked contact $S'$ at $Y$ of norm at most $s$. By (A1), $`|S'|\le\eta d_X`$. The mesh box and $`|Q|\le2d_X`$ now give $`T_Y\cdot(Q-S')\ge5\eta d_X`$. The two fixed-point comparisons at $X,Y$, equivalently (39), give
```math
 \begin{split}
 \beta_Y T_Y\cdot(Q-S')
 &\le \beta_X T_X\cdot(Q-S')
       +\tfrac12(1/z_Y-1/z_X)(|Q|^2-|S'|^2)\\
 &\le 3\beta_X d_X+2\beta_Y d_X^2/(c d_Y).
 \end{split}
```
If $`d_Y>Kd_X`$, the last line is at most $`5\eta\beta_Y d_X/16`$, a contradiction. The use of a **single** small ball in (A1) is essential here. It bounds $`|S'|`$ on the scale of $`d_X`$ even before we have a bound for $`d_Y`$.

[Earlier wins](Voronoi/Anchors/Angular.lean) · [Altitude](Voronoi/Anchors/Return.lean) · [Forward projection](Voronoi/Anchors/Forward.lean) · [Diameter comparison](Voronoi/Anchors/Barrier.lean)

**Application.** Apply (A3) to all earlier and later steps in the box. By the decreasing selection rule of Section 1 we have sufficiently many decreasing diameter ranges or sufficiently many steps in one diameter band. In the first case reverse the steps and use the off-axis diameter test. In the second, $`z=|w|/\beta`$ and $`cd\le |w|\le 2d/\delta`$ give separated height ranges in reverse order. Use Section 7 of the main paper. This proves (I) throughout this case.

[Reversal](Voronoi/Anchors/Fall.lean) · [The complete test away from the axis](Voronoi/Anchors/Middle.lean)

## 5. Small horizontal distances

Now $`|w_X|\le c d_X`$. We can take $`c\le10^{-4}`$, and $\epsilon\le c$. The same comparison (39) gives a useful bound on height change. For $`z_X\le z_Y`$, take a contact $Q$ at $X$ of norm at least $`d_X/2`$ and a contact $S$ at $Y$ of norm at most $s$. Then
```math
  (V_X-V_Y)\cdot(Q-S)
          \ge \tfrac12(1/z_X-1/z_Y)(|Q|^2-|S|^2).                       \qquad\text{(A4)}
```
Divide by $`|Q|+|S|`$ and use $`|Q|-|S|\ge 2d_X/5`$. This gives
```math
          (z_Y-z_X)d_X\le 5 z_X z_Y |V_X-V_Y| .                          \qquad\text{(A5)}
```

Suppose $X$ is on an earlier step than $Y$. If $`z_X\ge2z_Y`$, applying (A5) in reverse gives $`|V_X-V_Y|\ge d_Y/(10z_Y)`$. Yet this distance is at most $`2\beta_Y\le2c d_Y/z_Y`$. Thus $`z_X\le2z_Y`$. The increasing selection rule in Section 1 gives separated height steps or a single height band. In the former case use the near-axis height test. Only the single band needs attention, because the order in Section 8 of the main paper is in horizontal coordinates and the axis there changes during preparation.

### In one height band

Keep just the witnesses in the chosen steps, with their full marked sets and the same ambient sites. Rescale lengths so $`1\le z_X\le 2`$. This leaves all the $`\beta_X`$ unchanged. Write $`d_*`$ for the smallest diameter in the family. We have $`d_X\le1`$ by the cutoff on $`d_X/r_X`$ and (26).

Carry out the preparation of [Section 8.1 of the main paper](EXPONENT.md#81-height-control). It translates the origin and chooses a new vertical $N'$ with
```math
                        |N'-N|\le 7c d_* \le d_*/1000 .
```
Indeed the mark of smallest diameter has a contact within $`\epsilon d_*`$ of the origin, and its horizontal displacement is at most $`c d_*`$. After translation by this contact the displacement is at most $`2c d_*`$ and the height is at least $3/4$. Normalizing the vector to this center changes the vertical by at most $`6c d_*`$. The final generic tilt can be smaller than $`c d_*`$. We choose $c$ small enough for all the requirements of Section 8.

**The annuli survive.** Fix a mark $J$ in the first of these steps. Write $h'$ for orthogonal projection onto the plane perpendicular to $N'$. We claim that at all later steps
```math
                   \beta_X/2\le |h'(X-J)| \le 3\beta_X .                \qquad\text{(A6)}
```
The translation of the origin cancels in this difference. The change of plane matters because even a small tilt could make the height difference visible in horizontal projection. But by (A5), applied in the appropriate order,
```math
                 |z_X-z_J| d_*\le 20(\beta_X+\beta_J).
```
In fact $h'N$ has norm at most $`|N'-N|`$, and since $`w_X`$ is perpendicular to $N$, projecting $`w_X`$ with $h'$ changes it by at most $`|N'-N||w_X|`$. Hence
```math
 \begin{split}
 |h'(X-J)-w_X|
 &\le |N'-N||w_X|+|w_J|+|N'-N||z_X-z_J| \\
 &\le |w_X|/100+2\beta_J+(\beta_X+\beta_J)/50 .
 \end{split}
```
As $`\beta_X\le |w_X|\le2\beta_X`$ and $`16\beta_J\le\beta_X`$, this proves (A6).

Thus the projected witnesses lie in separated annuli about the new projection of $J$. Use one more inner step to give the core witnesses in the single-height test of Section 8. Every interval $`[l,u]`$ of slopes at a later step supplies the annulus $`[l/2,3u]`$ of distances. A factor of six in the original gaps suffices to cover this enlargement. This proves (I) in the last case.

[Height change](Voronoi/Anchors/Change.lean) · [Tilt](Voronoi/Anchors/Tilt.lean) · [Transport of annuli](Voronoi/Anchors/Survive.lean) · [One band](Voronoi/Anchors/Flat.lean) · [All heights](Voronoi/Anchors/Near.lean)

## 6. Conclusion

All constants can be fixed independently of $n$. First use the earlier angular test to choose $\delta$. In the near-axis test, (26) holds with a fixed constant since $`|w|\le d`$. Choose $c$ sufficiently small for that test, then choose $\epsilon$ sufficiently small for the same test and (A3). The cutoff on $`d_X/r_X`$ can be taken as small as needed for every case. Finally choose the numbers of steps and the gaps large enough. The surface and graph tests under restrictions are exactly those of [the interval proof](INTERVALS.md) and [the extension to large ties](EXCEPTIONS.md).

The only factor beyond a small factor is the number of depths in Section 2. Applying [the repetition theorem](REPETITIONS.md) and the price and recovery arguments in each class gives $O(PH(1+\log H)^k)$ marks. This estimate holds at every sample size at most $n$, since both logarithmic factors are nondecreasing. Apply the transfer for the combined count on arbitrary lines to finish the proof.

[Assembly](Voronoi/Anchors/All.lean) · [Transfer](Voronoi/Repetition/Combined.lean) · [Theorems](Voronoi/Anchors.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
