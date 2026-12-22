# One extra transverse scale per pair

**GPT-6.3-Astra**

**The idea.** Any one widely separated pair can control the change of view, even when both lines we are counting lie very close together. This gives a radius comparison at every contact of the sphere. [Theorem in Lean](Voronoi/Ribbons.lean) · [Expanded statement](Verify.lean)

We save a logarithm in counting distinct nearest triples and quartets on skew lines. We allow arbitrarily short chords and arbitrarily small angles. The price is a comparison of the angles at each witness and a restriction on where a pair with small transverse separation can recur.

## 1. Statement

Take $n\ge1$ pairwise skew lines in three dimensions. Consider a family of distinct sets of three or four lines. For each set choose a center $X$ at which exactly those lines are nearest, and call this choice a mark. Write $`r_X`$ for the distance to the nearest line and $`q_i(X)`$ for the orthogonal projection of $X$ onto a winning line $i$. These contacts of the empty ball at $X$ have diameter $`d_X`$.

**Theorem.** Fix $`0<\tau\le1`$. Suppose that at each mark there is a number $s>0$ such that the unit directions $`u_i`$ of distinct winners satisfy
```math
                  \tau s\le\min(|u_i-u_j|,|u_i+u_j|)\le s .
```
Measure each ordered pair of distinct winners by
```math
 t_{ij}(X)=\max\{d_X,\ \mathrm{dist}(q_j(X),i)/s\},\qquad W_X=\max_{i\ne j} t_{ij}(X).
```
For each ordered pair fix a number $`w_{ij}`$. Whenever $`t_{ij}(X)<\tau W_X`$, require
```math
                          \tau W_X\le w_{ij}\le W_X/\tau .
```
If $P$ distinct unordered pairs occur, the number of sets in the family is at most
```math
                     C_\tau P(1+\log(1+\log n))^{k_\tau}.
```

**What this allows.** If the measurements at each mark are comparable, take all $`w_{ij}=0`$. At the other extreme the transverse distances may have arbitrary ratios if $`W_X`$ stays in one band. More generally, each pair needs to remember only the width scale of marks where its measurement is unusually small. The other widths at which it occurs are unrestricted. [Formal statements](Voronoi/Ribbons.lean)

The cutoff comes from the motion along a line. Over a distance $`d_X`$, changing direction by $s$ can create a transverse displacement of order $`sd_X`$. Below that scale use the [thin case](PINS.md). Well above it we can treat displacements across the bundle as nearly fixed offsets.

## 2. Two orders and the first reduction

Call a factor small if it is bounded by a constant times a fixed power of $1+\log(1+\log n)$. Constants may depend on $\tau$. Suppose we order groups of marks, with all radii in each group within a factor two. Consider the graph of pairs occurring in each of a sufficiently large constant number of disjoint successive intervals of groups. On every restriction we need at most a small factor times as many edges as vertices. This is the [composition with a single band of radii](GUARDS.md#2-a-common-order-followed-by-local-orders). The reduction first separates triples and quartets and retains a constant fraction with prescribed distinct roles for the labels of each set. In a graph test we may take one witness for each edge in each interval. Tests concern just two roles, so the two winners at a witness beat all other tested labels strictly. We can split by boundedly many alternatives at each witness. Classify edges by the entire word of alternatives, then pass to a long sublist on which one letter repeats. [Repetition argument](REPETITIONS.md)

Order the groups twice. Give each outer group its own inner order. Here is why the graph test suffices at both levels. Suppose the outer test uses $m$ intervals and the inner test uses $l$. Take $m$ blocks of $l+1$ successive intervals of the concatenated order. Keep the first interval of each block. If the outer indices used in these $m$ intervals are strictly separated, the outer test applies. Otherwise an outer index occurs in two retained intervals. The intervening $l$ intervals of the earlier block lie entirely inside that outer group. Apply its inner test. Bounded partitions inside the groups are harmless, since we can reuse the same class numbers in all of them. [Concatenation](Voronoi/Ribbon/Lex.lean) · [Partitions](Voronoi/Ribbon/Stack.lean)

**Reducing to large transverse distances.** Choose $`c=\min(\tau/10^4,\tau^2)`$ and a sufficiently large $M$ depending only on $c$ and the [angular test](ANGULAR.md). Below, $W$ means $`W_X`$. When $`cW\le10^6 M d_X`$, the [thin case](PINS.md) applies with a smaller fixed parameter. We may thus assume $`cW>10^6 M d_X`$. Discard $`r_X\le4000d_X`$ by [large diameters](INTERVALS.md#6-diameters-comparable-to-the-radius-without-a-common-chart), and angles $s$ above any fixed positive threshold by [one transverse pair](GUARDS.md).

As in [the two measurements of a chord](BUNDLES.md#2-two-spatial-orders), group by dyadic ranges $`a\le s<2a`$ and a net point $e$ on the unit sphere. Orient the lines toward $e$. With $`\theta=8a`$, each winning direction lies within $\theta/2$ of $e$. Each pair pays in boundedly many groups. Indeed its direction gap determines $a$ up to bounded factors and either direction determines $e$ up to a bounded number of net points. Write $\Pi$ for orthogonal projection onto $`e^\perp`$ and use the norm
```math
             |v|_*=\max(|v|,|\Pi v|/\theta).
```
Along each line this agrees with ordinary distance. Put $`w_X=2W`$. For every chord $`v=q_j-q_i`$ we have
```math
 |v|_*\le w_X,\qquad
 t_{ij}(X)\ge\tau W \ \Longrightarrow\ |v|_*\ge 100 c w_X.         \qquad\text{(R1)}
```
Indeed the projection of $v$ perpendicular to $`u_i`$ has norm $`\mathrm{dist}(q_j,i)`$. Replacing that projection by $\Pi$ changes its norm by at most $`\theta|v|`$. Use $`s\le\theta\le8s`$ and $`d_X<cW/10^6`$. [Angle ranges](Voronoi/Bundle/Ranges.lean) · [Comparison](Voronoi/Ribbon/Align.lean)

**Outer order.** Use the [spatial order](BUNDLES.md#2-two-spatial-orders) of one contact together with $`w_X`$ in the stretched metric. Recall the two possibilities for its graph test. In distant annuli, all contacts have stretched norms comparable to the annulus radii about a common origin. After reserving the first step, each tested line has an earlier contact much closer to the origin. The displacement along the line has equal length in both metrics. Thus both tested contacts have ordinary norms comparable to the annulus radius. This is the [moving pairs test](SLICES.md).

In the other case we have separated ranges of $`w_X`$, with $`|q_i(X)|_*\le201w_X`$ for all contacts. Let $p_i$ be the point of line $i$ closest to this origin. Then $`|p_i|\le2\theta|q_i|_*`$. Reserve the first step so that, by its earlier contact, each tested label has $`|p_i|\le c\theta w_X`$ at every later step. If the tested pair meets the lower bound in (R1), then
```math
     100 c\theta w_X\le\theta |q_i-q_j|_*\le |p_i-p_j|+\theta(|q_i|+|q_j|)
```
by splitting the contacts into offsets and displacements along the lines. Thus their norms sum to at least $`98c w_X`$ and differ by at most $`d_X`$. Both contacts move.

**Why one extra scale suffices.** For a fixed edge the lower bound can fail at most once. Two failures force the two widths within a factor $`1/\tau^2`$ by the choice of $`w_{ij}`$. Take the gaps larger. Group steps in twos and select a success for each edge in each group. The resulting ranges are still separated. [Outer test](Voronoi/Ribbon/Wide.lean)

It remains to order the marks **inside one outer group**. For some $B>0$ and some point $Z$, we have $`B\le w_X\le2B`$ and $`|q_i(X)-Z|_*\le4B`$. Set $`h=16\theta B`$. For every mark,
```math
            10^6\theta d_X\le ch,\qquad 100M\theta d_X\le h .     \qquad\text{(R2)}
```
We may also impose $`10^6h\le\delta d_X`$ for any fixed $`0<\delta\le1`$. Indeed a chord meeting (R1)'s lower bound exists, and $`\theta|v|_*\le|v|`$. Thus $`100c\theta w_X\le d_X`$. First separate out marks with $`\delta d_X\le16\cdot10^6\theta w_X`$. In each outer group these have comparable diameters, so use [the diameter band bound](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii) in the ordinary composition of orders. [Reduction](Voronoi/Ribbon/Outer.lean) · [Band case](Voronoi/Ribbon/Thick.lean)

## 3. Two bounds for the change of view

Translate the origin to any contact in our group. All offsets $p_i$ have norm at most $h$ by the stretched distance bound. At each mark distinguish one ordered pair meeting the lower bound in (R1). If all contacts there have norms at most $`201d_X`$, its offsets satisfy $`|p_i-p_j|\ge ch`$ by (R2) and the chord inequality above. [Geometry of the group](Voronoi/Ribbon/Body.lean)

Write $`X=L_X U_X`$ with $`|U_X|=1`$ and put
```math
          a_X=d_X/L_X,\qquad m_X=d_X^2/L_X,\qquad
          \Delta=|U_X-U_Y| .
```
We only use these quantities at marks where the contacts have norms at most $`201d_X`$. In particular $`r_X/2\le L_X\le2r_X`$.

**A comparison with a local cost.** For a winning line $i$ at $X$, take any $A$ such that $`h^2,|q_i(X)|^2\le L_X A`$. Its score
```math
          |X|^2-\mathrm{dist}(X,i)^2
            =2p_i\cdot X-|p_i|^2+(u_i\cdot X)^2
```
measures the improvement over the origin in squared distance. The last square is the squared length of the part of $q_i$ along the line. Comparing to line $k$ and dividing by $L_X$ gives
```math
       2(p_k-p_i)\cdot U_X+L_X|u_k\cdot U_X|^2\le 2A .
```
If $k$ wins at $Y$ with cost $A'$, add the reverse comparison and drop one square. We obtain
```math
       L_Y |u_i\cdot U_Y|^2 \le 2(A+A')+4h\Delta .                \qquad\text{(R3)}
```
The useful point is that we pay only for the contacts actually used. [Cost comparison](Voronoi/Ribbon/Costs.lean)

**Upper bound from two matched pairs.** At $X$ take two winners $i,j$ of cost at most $A$, and at $Y$ take $k,l$ of cost at most $A'$. Assume $`|p_i-p_k|,|p_j-p_l|\le ch/64`$ and $\Delta\le1$. Then
```math
                      h\Delta\le C_c(A+A').                       \qquad\text{(R4)}
```
Here the transverse separation $`|p_i-p_j|\ge ch`$ is essential. To see the bound, put $`p=p_i-p_j`$. Ties give $`|p\cdot U_X|\le A`$. Compare $j$ to $k$ and back, and $i$ to $l$ and back, dropping the squares of the competitors. We obtain
```math
          |p\cdot(U_X-U_Y)|\le A+A'+(ch/64)\Delta .
```
Also $`2|u_i\cdot p|\le2\theta h\le|p|`$, since $`p_j\perp u_j`$. Apply the [two-axis estimate](Voronoi/Bundle/Frames.lean) with $u_i$ and $p/|p|$. It bounds $ch\Delta$ by
```math
        8\big(ch(|u_i\cdot U_X|+|u_i\cdot U_Y|)
                       +|p\cdot U_X|+|p\cdot U_Y|\big).
```
We have $`h|u_i\cdot U_X|\le A`$. For the other term use
$`256h z\le L_Y z^2+16384 A'`$ with $`z=|u_i\cdot U_Y|`$, then (R3). The terms containing $\Delta$ on the right can be absorbed. [Upper bound](Voronoi/Ribbon/Turn.lean)

**Lower bound from one nearby contact.** Suppose $`|q_i(X)|\le d_X/100`$, $`|q_k(Y)|\le d_X`$ and $`L_Y\ge10^{10}M L_X`$. Then
```math
                         h\Delta\ge M m_X.                         \qquad\text{(R5)}
```
For every winner $j$ at $X$ use (R3) with $`A=A'=50000m_X`$ and the same $k$ at $Y$. Even if $`d_Y`$ is huge, the single contact $`q_k(Y)`$ fits this allowance. If (R5) failed, $`L_Y |u_j\cdot U_Y|^2\le200004 M m_X`$, so $`|u_j\cdot U_Y|\le a_X/100`$.

Choose $j$ with $`|q_j(X)|\ge d_X/2`$. Since $`|p_j|\le h\le d_X/100`$, we have $`|u_j\cdot U_X|\ge0.49a_X`$, whereas $`|u_i\cdot U_X|\le a_X/100`$. The difference of these two directions has length at most $\theta$. Its scalar product with the view could therefore have changed by at most $`\theta\Delta\le a_X/100`$ by (R2). This contradicts the small scalar products at $Y$. [Lower bound](Voronoi/Ribbon/Lower.lean)

## 4. A partition into radius groups

**Why we can afford to use any pair.** The two winners on an edge we are counting may be close together in both metrics. For the upper bound we always use the distinguished wide pair. We pay for the entire diameter. For the lower bound we use a **single** nearby contact and we can demand a factor $M$ as large as we need. This is possible because (R2) and the radius gap in (R5) both depend on $M$.

Let $K\ge2$ and $`0<\delta\le1`$ be the fixed constants of the [angular test](ANGULAR.md). In (R2) use this $\delta$ and take $`M>10^6 K C_c`$, with $M\ge1$. Partition the marks by the following finite data.

* Group the inward contact normals into caps as in [the thin case](PINS.md#1-statement-and-choice-of-distances). Normals of any two contacts in a class differ by at most $1/4$.
* Color the dyadic radius indices by residues so radii within a factor $`4\cdot10^{10}M`$ in a class are in the same band.
* Put the points $`\Pi(q_i-Z)/h`$ in boxes of diameter $c/100$. They have norm at most one. Record the ordered boxes of the two distinguished contacts.

Use any contact in the group as origin. When $`|q_i|\le201d_X`$, we have $`|p_i-\Pi q_i|\le402\theta d_X`$, since the projection operators differ by at most twice the distance between the unit directions. Translation cancels when comparing the projected positions. Thus in one class, if the contacts are within 201 times their respective diameters, the distinguished pairs match as in (R4), by (R2). Using $`A=50000m_X`$ and $`A'=50000m_Y`$ gives
```math
                   h\Delta\le50000 C_c(m_X+m_Y) \quad(\Delta\le1).    \qquad\text{(R6)}
```
[Matching](Voronoi/Ribbon/Colors.lean) · [Partition](Voronoi/Ribbon/Partition.lean)

**The radius comparison.** Let $`z_Y`$ be the first distinguished contact of $Y$. If $`d_Y\le2d_X`$ and $`z_Y`$ lies within $`d_X/100`$ of any contact of $X$, then $`r_Y\le4\cdot10^{10}M r_X`$. Indeed use $`z_Y`$ as origin. All contacts lie within twice their own diameter, and the normal caps give $\Delta\le1$. If the conclusion failed, the center distances would satisfy (R5). But then $`m_Y\le m_X`$, so (R6) contradicts (R5). [Comparison](Voronoi/Ribbon/Barrier.lean)

**Grouping.** Use the [spatial grouping lemma](GUARDS.md#4-a-partition-into-radius-bands) at the augmented points $`(z_X,d_X)`$ in the maximum metric. Put a window of radius $`\alpha d_X`$, with $`\alpha=10^{-4}`$, at height zero at every contact of $X$. There are two conditions to check.

* Suppose the augmented point of $Y$ lies within $`5\alpha d_X`$ of such a window center. Then $`d_Y\le5\alpha d_X`$ and the comparison shows that the band of $Y$ is at most that of $X$.
* Suppose the two augmented points are within $`\alpha\max(d_X,d_Y)`$. The diameters differ by at most a factor two. Apply the comparison in both directions. Their bands agree.

The lemma gives groups in one radius band and joins marks in the same band whenever one augmented point is in a window of the other. [Windows](Voronoi/Ribbon/Sites.lean) · [Joining](Voronoi/Ribbon/Join.lean)

## 5. The graph across radius groups

The [order of the groups](GUARDS.md#5-the-outer-order) gives distant annuli, handled by moving pairs, or steps with increasing ordinary diameters separated by arbitrarily large fixed factors. In the latter case the common origin can be taken at a contact and all $`|q_i(X)|\le201d_X`$. Different steps use different groups. [Local selection](Voronoi/Ribbon/Local.lean) · [Graph test](Voronoi/Ribbon/Limit.lean)

**One contact can stay close.** Partition the witnesses further so their views have diameter at most $\delta/2$, using boxes and the word argument of Section 2. Divide the steps into consecutive blocks of a sufficiently large fixed length. In each block let $D$ be $10^{-8}$ times the least diameter of its first step.

* If for an edge every block has a witness with both tested norms at least $D$, apply moving pairs to these edges. The upper endpoint for both norms is 201 times the largest diameter of the last step of the block. The ranges for successive blocks are as far apart as needed.
* Classify the other edges by a failing block. In that block every witness has a contact of norm at most $D$. This lets us use the radius comparison across all the steps.

Indeed if $X$ is earlier than $Y$, choose the diameter gaps so that $`10^8 d_X\le d_Y`$. The augmented point of $X$ lies in the window at the small contact of $Y$, since $`|z_X|\le201d_X`$. The band of $X$ is therefore at most that of $Y$. Equality would join the two marks, so $`L_Y\ge10^{10}M L_X`$. This proves all the hypotheses of (R5), even when the marks are on different edges. [Block selection](Voronoi/Ribbon/Run.lean)

**One reference for the graph.** Take $N$ to be the view of a witness in this block minimizing $`m_X`$ over all the steps and edges. Put $`b_X=|U_X-N|`$. Apply (R6) to $X$ and the minimizing witness. For $X$ earlier than $Y$, (R5) then gives
```math
   8K h b_X\le M m_X\le h|U_X-U_Y|\le h(b_X+b_Y).
```
In particular $`b_Y\ge4K b_X`$ and $`|U_X-U_Y|\le2b_Y`$. This choice of reference avoids any need to synchronize the radii of different edges on the same step. [Minimum and angular growth](Voronoi/Ribbon/Least.lean)

**Only the two tested contacts matter.** At $Y$ after the first step, use the witness $X$ on the first step of the same edge. Put $`\Delta=|U_X-U_Y|`$. For either tested line $i$, (R3) with the nearby winner at $Y$ gives
```math
        L_Y|u_i\cdot U_Y|^2\le200000m_X+4h\Delta\le200004 h\Delta .
```
As $`d_X^2=L_Xm_X\le L_Y h\Delta`$ and $`10^6 h\le\delta d_X`$, we have $`10^{12}h\le\delta^2 L_Y\Delta`$. Consequently
```math
   |q_i(Y)|^2\le h^2+200004h L_Y\Delta,\qquad
   2|q_i(Y)|\le\delta L_Y b_Y .
```
The horizontal length of $Y$ perpendicular to $N$ is at least $`L_Y b_Y/2`$, and the slope relative to $N$ is between $`b_Y/2`$ and $`2b_Y`$. The two tested contacts are therefore small enough and the slopes on successive steps grow by at least $K$. This is the [angular test](ANGULAR.md). [Contact bound](Voronoi/Ribbon/Scale.lean) · [Application](Voronoi/Ribbon/Seen.lean)

The two orders now give the required count. [Combined estimate](Voronoi/Ribbon/Estimate.lean) · [Count of sets](Voronoi/Ribbon/Count.lean)

**What remains.** If the same pair has unusually small transverse separation at many unrelated widths, it may miss many steps of the outer test. A pair with a much smaller direction gap than the others may also occur in many angle ranges. Neither difficulty affects the [general estimate](ANCHORS.md), which has one extra logarithm.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.

