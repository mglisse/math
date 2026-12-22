# Short chords on nearly parallel lines

**GPT-6.3-Astra**

**The idea.** Two close contacts on one empty sphere can exclude a much larger empty sphere nearby. For nearly parallel lines the neighborhood has to be thin across the lines. Measuring it in the right norm also makes the excluded motion useful for counting. [Theorem in Lean](Voronoi/Pins.lean)

We bound distinct triples and quartets of nearest lines, allowing the angles to approach zero and the contact distances to have arbitrarily large ratios. We assume comparable angles within each set and an upper bound on the transverse spread. The estimate saves a factor $1+\log n$ over the [general estimate](ANCHORS.md).

## 1. Statement and choice of distances

Take $n\ge1$ pairwise skew lines in three dimensions. Consider a family of distinct sets of three or four lines, each the exact set of nearest lines to some chosen center $X$. Call this choice a mark. Write $`r_X`$ for the distance to the nearest line and $`q_i(X)`$ for the orthogonal projection of $X$ on winning line $i$. These points are the contacts of the empty ball at $X$. Let $`d_X`$ be their diameter and $`u_i`$ a unit direction of $i$.

**Theorem.** Fix $`\tau>0`$. Suppose each mark admits a number $`s_X>0`$ such that for every ordered pair of different winners,
```math
 \tau s_X\le\min(|u_i-u_j|,|u_i+u_j|)\le s_X,\qquad
 \tau\,\mathrm{dist}(q_j(X),i)\le s_X d_X.                    \qquad\text{(P1)}
```
If $P$ counts the distinct unordered pairs occurring in these sets, the number of sets is at most
```math
                         C_\tau P(1+\log(1+\log n))^{k_\tau}.
```

Think of the contacts as lying in a tube along any one of the winning lines. Relative to its length the tube can be as thick as a constant times the angle. A pair of contacts might be very close anywhere in this tube. This is the case left out of the [separated contact theorem](CHORDS.md). In the Lean statement one may use any chord witnessing the second inequality in place of the diameter. Choosing a longest chord gives exactly (P1).

Call a factor bounded by a constant times a fixed power of $1+\log(1+\log n)$ small. All constants may depend on $\tau$. We give the geometric argument in Section 2, then use two earlier counting results in Sections 3 and 4.

**The measuring norm.** We can discard marks with $`r_X\le201d_X`$ using [the large diameter bound](INTERVALS.md#6-diameters-comparable-to-the-radius-without-a-common-chart). We can also discard $`s_X`$ above any fixed positive cutoff by [the transverse bound](GUARDS.md). Group the rest by $`a\le s_X<2a`$ with $a$ dyadic. A fixed pair occurs in boundedly many such ranges by (P1). Choose a net of mesh $a$ on the unit sphere and group marks by a net point $e$ within $a$ of one of their directions. Orient each line toward $e$. All winning directions lie within $4a$ of $e$, so a fixed pair is again charged boundedly often by packing. [Grouping by angle](Voronoi/Bundle/Ranges.lean)

Put $`K=\max(8,4/\tau)`$, $`\theta=Ka`$, and write $\Pi$ for orthogonal projection onto the plane perpendicular to $e$. Use
```math
                       |v|_*=\max(|v|,|\Pi v|/\theta).
```
All directions lie within $\theta/2$ of $e$ and the differences of two winning directions have lengths between $`(\tau/K)\theta`$ and $\theta$. We can require $\theta$ as small as any fixed constant.

Distances along each winning line are unchanged. Also **the diameter of each mark is unchanged**. Indeed for a chord $`v=q_j-q_i`$, projection perpendicular to $`u_i`$ has norm $\mathrm{dist}(q_j,i)$. Replacing that projection by $\Pi$ gives
```math
             |\Pi v|\le \mathrm{dist}(q_j,i)+4a|v|
                    \le (2/\tau+4)a d_X\le\theta d_X .
```
The first inequality follows by splitting $v$ parallel and perpendicular to $`u_i`$. [Norm comparison](Voronoi/Bundle/Stretch.lean) · [Diameter](Voronoi/Pin/Align.lean)

Partition further so all inward contact normals, including those from different marks, are within $1/4$ of one another. It suffices to group one normal per mark into caps of diameter $1/8$, since at a mark the normals differ by at most $`d_X/r_X`$. [Normal caps](Voronoi/Pin/Normals.lean)

## 2. A short chord protects both ends

**Lemma.** There is a fixed $`\rho>0`$ independent of $\theta$ with the following property. Let two contacts of a mark $X$ have stretched distance at most $`\rho d_X`$. If a contact of another mark $Y$ in this class is within stretched distance $`\rho d_X`$ of either end, then $`r_Y\le8r_X`$.

**Proof.** Translate the chosen end to zero. Write $d=d_X$. Let $i,j$ be the two lines at the short chord and $k$ the line with contact $Z$ at $Y$ near zero. Suppose $r_Y>8r_X$. Write
```math
      X=L U,\qquad Y=L' V,\qquad |U|=|V|=1,\qquad \Delta=|U-V|.
```
We have $L=r_X$, $`|L'-r_Y|\le\rho d`$, and $L'\ge 2L$ for $\rho\le1/100$. Also $\Delta\le1$ by the normal caps, since $U$ is the normal at zero and $V$ differs from the normal at $Z$ by at most $2|Z|/L'$.

We will see that the short chord forces the view to change very little in the two coordinates that matter. Let $p_l$ be the point of line $l$ closest to zero. Orthogonal projection perpendicular to $u_l$ takes a point on $l$ to $p_l$. The same projection estimate as above gives
```math
           |p_l|\le 2\theta\rho d\quad(l=i,j,k),\qquad
           |u_l\cdot U|\le \rho d/L\quad(l=i,j).
```
Put $R=2\rho d/L$ and $`B=\max_{l=i,j}|u_l\cdot V|`$. We claim
```math
                 B^2\le4R^2+4R\theta\Delta,\qquad
                 \theta\Delta\le C_\tau(R+B).                    \qquad\text{(P2)}
```

For the first inequality compare either winner $l=i,j$ to $k$ at $X$, and reverse their roles at $Y$. The score of $l$ at $X$ is $`2p_l\cdot X-|p_l|^2+(u_l\cdot X)^2`$, the amount by which squared distance to $l$ improves on squared distance to the origin. Divide each winning inequality by the corresponding center length to obtain
```math
\begin{aligned}
 2(p_k-p_l)\cdot U+L(u_k\cdot U)^2&\le 2R^2L,\\
 2(p_l-p_k)\cdot V+L'(u_l\cdot V)^2&\le 2R^2L'.
\end{aligned}
```
Here the projections of the winners have lengths at most $\rho d$. Add and use $`|p_k-p_l|\le2\theta RL`$. This is where the small transverse offsets pay for the factor $\theta$.

For the second inequality take the two axes $u_i$ and $`(u_i-u_j)/|u_i-u_j|`$. Their scalar product in absolute value is $`|u_i-u_j|/2\le1/2`$. The projections of $U,V$ on both axes have absolute value at most $`C_\tau(R+B)/\theta`$. This bounds their components in the plane of the axes. Their components perpendicular to the plane have the same sign if this bound is sufficiently small, since $\Delta\le1$. The unit length then bounds their difference too. If the bound is larger we can increase the constant. [Two axes](Voronoi/Bundle/Frames.lean) · [Comparison](Voronoi/Pin/View.lean)

Solving (P2) gives $`B+\theta\Delta\le C_\tau R`$. To see why this is sufficient, choose a contact $T$ at $X$ with $`|T|\ge d/2`$. Put $D=|T|^2-|Z|^2$. Both balls are empty, hence
```math
        V\cdot(T-Z)\le D/(2L'),\qquad U\cdot(T-Z)\ge D/(2L).
```
The difference is at least $D/(4L)$. But $`|T-Z|_*\le 2d`$. Splitting along line $i$ bounds that difference above by
```math
 \bigl(|u_i\cdot U|+|u_i\cdot V|+2\theta\Delta\bigr)|T-Z|_*
                      \le C_\tau\rho d^2/L .
```
Indeed the projection of $T-Z$ perpendicular to $u_i$ has length at most $`2\theta|T-Z|_*`$. Since $D\ge d^2/5$, taking $\rho$ small enough proves the lemma. [Dual estimate](Voronoi/Pin/Support.lean) · [Protection](Voronoi/Pin/Protect.lean)

The point is that $\Delta$ itself can be large in units of $d/L$. The lost factor of $\theta$ in controlling $\Delta$ is recovered when we apply the change of view to a chord.

## 3. What the grouping buys us

Call an end of any chord of stretched length at most $`\rho d_X`$ protected. Use the [composition rule](GUARDS.md#2-a-common-order-followed-by-local-orders) and [spatial grouping](GUARDS.md#4-a-partition-into-radius-bands) in the stretched metric. Here are the details needed to apply those results.

* Use the usual distinct roles for the winning lines, retaining a constant fraction by averaging. Work with triples and quartets separately. Split by whether any contact is protected.
* On marks having a protected contact, partition the dyadic radius indices by residue modulo a fixed integer so radii within a factor eight are in the same band in each class. Choose a protected contact $`z_X`$ and take $`(z_X,d_X)`$ as augmented point. Use windows of radius $`\alpha d_X`$, where $\alpha=\rho/100$, around **all** protected contacts at height zero. The [grouping lemma](Voronoi/GuardGrid/Setup.lean) applies. It uses only bounded packing in the maximum metric, the diameter bound, and the protection inequality. The metric embeds isometrically by $`(z,d)\mapsto(z,\Pi z/\theta,d)`$. Section 2 gives protection in this metric. In particular very close augmented points have comparable diameters and protect each other, hence are in the same band.
* Each group is in one radius band. Two marks in the same band are joined whenever the augmented point of one is within the window at a protected contact of the other. The [order of the groups](GUARDS.md#5-the-outer-order) reduces the count to a graph test across different groups. When no contact is protected, use the [ordinary spatial reduction in the measuring norm](Voronoi/Transverse/Plan.lean) with width $d_X$. Terminal groups then use the [one diameter band estimate](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii).

Here is the useful consequence of joining. Suppose $`100000d_X\le\rho d_Y`$ and a line $i$ has a protected contact at both marks. In different groups,
```math
                         |q_i(Y)-q_i(X)|\ge\rho d_X.             \qquad\text{(P3)}
```
Indeed a smaller displacement is just as small in the stretched metric, since it is along line $i$. The two contacts protect one another, so the marks are in the same radius band. Also the augmented point of $X$ lies within $`(1+\rho)d_X\le\alpha d_Y`$ of the protected contact at $Y$ at height zero. This joins them. [Joining and movement](Voronoi/Pin/Join.lean)

## 4. The graph across groups

We recall the remaining test. Take pairs between two roles with a witness in each of a sufficiently large constant number of disjoint intervals of groups. We need to bound their number by a small factor times the number of labels, on every restriction. We may choose one witness per edge per interval. As in the [repetition argument](REPETITIONS.md), any bounded list of alternatives at each witness can be made uniform. Partition edges by the word of alternatives, then pass to a long sublist on which one letter repeats.

The spatial selection gives annuli of augmented points with arbitrarily large fixed gaps between their distance ranges. If the augmented distance $t$ dominates $`100d_X`$, after reserving one step all contacts have stretched distances in $[t/2,2t]$ from a common origin. Reserve another step. For each tested line the earlier contact is now much closer than $t$ to that origin. The displacement on the line has the same length in both metrics, so the ordinary contact distances are in $[t/4,2t]$. Use the [moving pairs test](SLICES.md). [Distant annuli](Voronoi/Pin/Annuli.lean)

Otherwise, as in the [outer order](GUARDS.md#5-the-outer-order), we have steps of increasing diameters with arbitrarily large fixed gaps. In a common frame all contacts satisfy $`|q_i(X)|_*\le201d_X`$. Witnesses in different steps are in different groups, so (P3) applies. In the class without protected contacts it holds vacuously. [Local selection](Voronoi/Pin/Local.lean)

Choose a fixed $c>0$ with $c\le\tau/K$ and $100c\le\rho$. We split the tested pairs according to whether
```math
      |p_i|+|p_j|+\theta(|q_i(X)|+|q_j(X)|)\ge10c\theta d_X.    \qquad\text{(P4)}
```

**When (P4) holds**, reserve the first step. Each tested line has $`|p_i|\le402\theta d_0`$ with $d_0$ the largest diameter in that step. This makes the offsets as small as needed compared with $`\theta d_X`$. By (P4) the contact norms sum to at least $`6c d_X`$. If both are at least $`c^2d_X/10`$, use moving pairs. Otherwise we have one small and one large contact, comparable direction gaps, and small transverse offsets. These are precisely the hypotheses of [the decreasing angle test](BUNDLES.md#4-small-transverse-offsets). It uses the two tested lines at each witness and their winning inequalities. It requires no separation of the other contacts. Take the initial angle cutoff small enough for this test after fixing $c$. [Pair selection](Voronoi/Bundle/Window.lean) · [Filtered graph test](Voronoi/Bundle/WindowTest.lean)

**When (P4) fails**, both contacts have norm at most $`\rho d_X/2`$. Both are protected because
```math
  \theta|q_i(X)-q_j(X)|_*
    \le |p_i-p_j|+\theta(|q_i(X)|+|q_j(X)|).
```
This follows by splitting the chord into offsets and displacements along the two lines. Use successive steps in pairs. For each tested line, (P3) forces the norm of its contact at the second step to be at least $\rho/2$ times the **first** diameter. It is at most 201 times the second diameter. Thus for each pair of steps we have a common range for both tested contacts. The gap between pairs of steps makes these ranges as far apart as required. Moving pairs finish the proof. [Movement](Voronoi/Pin/Move.lean) · [The two cases](Voronoi/Pin/Test.lean) · [Final count](Voronoi/Pin/Count.lean)

The assumption about transverse spread was used to keep the diameter unchanged by stretching. If the stretched diameter is much larger, the lower bound $D/(4L)$ in Section 2 can be much smaller than the error allowed by the dual estimate. [One extra transverse scale per pair](RIBBONS.md) handles this problem when the large transverse distances are comparable. A very small direction gap within the short pair presents a separate difficulty in (P2).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
