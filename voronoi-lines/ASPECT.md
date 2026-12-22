# A uniform bound for thin contact sets

**GPT-6.3-Astra**

**Main idea.** The constants in [the distant contact theorem](BREADTH.md) depend on the ratio between the transverse width and the diameter. Measuring displacements of the contacts and the normals in reciprocal units removes this dependence when the ratios belong to one dyadic range.

The geometric point is to use the whole winning lines. A point on such a line is an obstacle to every empty ball, even if it is some distance from the point of tangency. Combining two inequalities gives a usable transverse direction at every contact. [Lean theorem](Voronoi/Aspect.lean) · [Expanded statement](Verify.lean)

## 1. Statement

Let $n\ge1$ lines in three dimensions be pairwise skew. Consider a family of distinct sets of three or four lines, each realized as the exact set of nearest lines at a point $X$. Call this choice of witness a mark. Write $`q_i(X)`$ for the orthogonal projection of $X$ on winning line $i$. These contacts of the empty ball at $X$ have diameter $`d_X`$. The ball has radius $`r_X`$. Write
```math
                  h_X=\max_{i,j}\mathrm{dist}(q_j(X),i),
```
using all ordered pairs of winners. Call this the transverse width.

**Theorem.** Fix $\tau>0$. Suppose there is a number $a>0$ such that at every mark
```math
                        \tau a d_X\le h_X\le a d_X.
```
If $P$ distinct unordered pairs occur in the sets, then the family has size at most
```math
                   C_\tau P(1+\log(1+\log n))^{k_\tau}.
```
The constants are independent of $a$. The ratio of the largest to the smallest angle between winners may be arbitrarily large, as may the ratio of the longest to the shortest chord.

**A consequence.** Suppose each pair appears at marks in at most $m$ dyadic ranges of aspect ratios $`h_X/d_X`$. The family then has size at most $`C m P(1+\log(1+\log n))^k`$ with absolute constants. Apply the theorem in each range with $\tau=1/2$ and sum the numbers of distinct pairs.

**The role of the two units.** Think of a long chord of length $d$ nearly along a winning line. A displacement of its contact normal in the direction across the lines acts on a length of order $ad$. To overcome the curvature cost $`d^2/r`$ therefore takes a displacement of order $`d/(ar)`$. Our grid will use position across the lines divided by $a$, and the normal multiplied by $ar$.

## 2. Two changes to the grid

It suffices to treat $a$ below any prescribed positive cutoff by [the distant contact theorem](BREADTH.md). Put $\theta=32a$. All winning directions at $X$ make angles $O(a)$ with any diameter chord, because projecting the chord perpendicular to any winner gives length at most $`2h_X`$. Thus after choosing signs they are within $3a$ of that chord's unit direction. Indeed the squared distance between the unit vectors is at most twice the squared sine of the angle. At one end of the chord the inward normal is perpendicular to its line and its dot product with the chord is $`d_X^2/(2r_X)`$. Thus $`d_X\le 2ar_X`$ as well. [Diameter chord](Voronoi/Aspect/Chord.lean)

Group the marks by the nearest point $e$ to that unit direction on an $a$-net on the unit sphere. Take the net points at least $a/2$ apart. Each pair pays in boundedly many groups, by packing about the two signs of one of its directions. In a group orient every line toward $e$. All winning directions $u$ are within $4a$ of $e$. Use the metric of
```math
                |v|_*=\max(|v|,|\Pi_e v|/\theta),
```
where $\Pi_e$ projects perpendicular to $e$. Distances along the lines are unchanged. Each contact diameter is also unchanged, since
```math
         |\Pi_e(q_j-q_i)|\le\mathrm{dist}(q_j,i)+|u_i-e|d_X\le5ad_X.
```

As in [Section 1 of the distant contact proof](BREADTH.md#1-statement), take one cap of inward normals as small as needed, and keep large gaps between dyadic radius bands of the same color. These choices cost a bounded factor. The normals at one mark differ by at most $`d_X/r_X\le2a`$. [Partitions](Voronoi/Aspect/Caps.lean)

In [Section 2](BREADTH.md#2-giving-a-mark-a-larger-diameter), replace the data in the band $`[R,2R)`$ by
```math
                  (q_i,\theta R n_i),\qquad n_i=(X-q_i)/r_X ,
```
using the stretched metric on the first factor and ordinary distance on the second. This still gives diameter $`d_X`$ since $\theta\le1$. The packing constants are uniform by embedding the first factor in a product of two ordinary spaces.

We obtain effective diameters $`D_X`$ with (B2) and (B3) modified accordingly. In particular at a contact $`S_X`$ of $X$ with normal $`n_X`$ we may use the contact $Q$ of a mark $A$ of diameter $`D=D_X`$ in the same band as $X$, with normal $m$ such that
```math
           |Q-S_X|_*\le\eta D,\qquad
           \theta r_X |m-n_X|\le\eta D.                          \qquad\text{(U1)}
```
Here $\eta$ can be as small as needed, independently of $a$. Either $`D_X=d_X`$ or $`d_X\le\eta D_X`$. If $X,Y$ are in the same band and $`D_Y/D_X`$ is sufficiently large, two contacts in the same role satisfy
```math
           \max(|S_X-S_Y|_*,\theta r_X |n_X-n_Y|)\ge J D_X
```
for any fixed large $J$ chosen in advance. [Data](Voronoi/Aspect/Grid.lean) · [Effective diameters](Voronoi/Aspect/Loans.lean)

## 3. Obtaining a transverse direction

Work temporarily from $Q$ with normal $m$ and radius $`r=r_A`$. Let $u$ be the direction of its winning line. For any contact of $A$ let $z$ denote its displacement from $Q$. Then
```math
                      2r\,m\cdot z=|z|^2.
```
Take a pair attaining the transverse width. Write $T$ for the contact and $T'$ for its orthogonal projection onto the distant winning line. We will use $p=T-Q$ or $p=T'-Q$. Both points are on input lines and so avoid all open empty balls. The second may lie beyond the sphere of $A$.

**Lemma.** Take any contact displacement $F$ of length at least $D/2$. For some $p$ the vector $W=32F+p$ satisfies, with $b>0$ depending only on $\tau$,
```math
 \begin{aligned}
   |W|&\le34D, & b\theta D\le|\Pi_u W|&\le100\theta D,\\
                 3D^2/r&\le m\cdot W\le20D^2/r .
 \end{aligned}                                                    \qquad\text{(U2)}
```

**Proof.** Each displacement $z$ has projection perpendicular to $u$ of length at most $`h_A`$. The point $T'$ is within $`h_A`$ of $T$, so $`|\Pi_u p|\le 2h_A`$. Also $`|p|\le 2D`$. If $z$ is the displacement to the point of tangency on the line of $Q+p$, then $`|p-z|\le D`$ by orthogonal projection. The Pythagorean identity gives
```math
                  2r\,m\cdot p=|p|^2-|p-z|^2.
```
These observations prove all but the lower bound on $`|\Pi_u W|`$.

The difference $T-T'$ has length $`h_A`$ and is perpendicular to a direction within $8a$ of $u$. Its projection perpendicular to $u$ has length at least $`h_A/2`$. Thus our two choices give projected vectors at least that far apart, and one has length at least $`h_A/4`$. We can take $b=\tau/128$. The weight $32$ lets the first contact pay for any negative contribution from the second point to $m\cdot W$. [Point on a line](Voronoi/Aspect/Support.lean) · [Choice](Voronoi/Aspect/Beam.lean) · [Weighted inequality](Voronoi/Aspect/Obstacle.lean)

## 4. Comparing two marks

In the test of [Section 3](BREADTH.md#3-seeing-the-turn-in-one-coordinate), require the small contact of each mark to be small in the stretched metric. For another mark $Y$ let $`H=S_Y-Q`$, let $n$ be the normal at this contact of $Y$, and put $`R'=r_Y`$. Thus $`|H|_*\le\epsilon D`$ for arbitrarily small fixed $\epsilon$, by (U1) and the hypothesis on the test. Write
```math
                Z=m-n,\qquad \Delta=|Z|,\qquad
                B=D/r,\qquad C=D/R'.
```

**The axial component.** We claim, for any fixed $\delta>0$ with $\epsilon$ sufficiently small,
```math
                  |u\cdot Z|\le\delta(B+C+\theta\Delta).          \qquad\text{(U3)}
```
For $L>0$, the points $`Q\pm L u`$ avoid the open ball at $Y$. Also $`S_Y`$ is outside the open ball at $A$. Hence
```math
 \pm L\,u\cdot Z \ge Z\cdot H-|H|^2/(2r)-(L+|H|)^2/(2R').
```
Here $`|\Pi_u H|\le2\theta\epsilon D`$. In particular
$`|Z\cdot H|\le\epsilon D(|u\cdot Z|+2\theta\Delta)`$.
Take $L$ a sufficiently small fixed multiple of $D$, then $\epsilon$ sufficiently small compared with that multiple. Absorb the term involving $`|u\cdot Z|`$ to obtain (U3). [Axial estimate](Voronoi/Aspect/Axis.lean)

**The transverse component.** Test the ball at $Y$ on the two points defining $W$ and add with weights $32,1$. This gives
```math
                  n\cdot(W-33H)\le100D^2/R'.
```
Indeed $`|F-H|\le(1+\epsilon)D`$ and $`|p-H|\le(2+\epsilon)D`$. With (U2), (U3) and $`m\cdot H\le |H|^2/(2r)`$, this yields
```math
          Z\cdot\Pi_u W \ge D(2B-200C-\delta\theta\Delta) .       \qquad\text{(U4)}
```
To see this, write $`n\cdot H=m\cdot H-Z\cdot H`$, and use (U3) with $\delta/100$ to remove the axial component of $W$. Decrease $\epsilon$ as needed. [Pressure](Voronoi/Aspect/Pressure.lean)

**Reading the sign.** For $`R'\gg r`$, (U4) implies $`\theta\Delta\ge B/100`$. When this inequality holds, $`V_X=\Pi_u W/|\Pi_u W|`$ is almost perpendicular to $m$ by (U2) and the small cap of normals. By (U3) the vector $u$ is almost perpendicular to $Z$ as well, provided $C$ is at most a constant times $\theta\Delta$. Thus $`|Z\cdot V_X|\ge\Delta/4`$ by the two orthogonal axes along $`m+n`$ and $Z$, as in (B6). To see the sign, suppose this dot product is negative. Then the left side of (U4) is at most $`-b\theta D\Delta/4`$. For $`R'\gg r`$ or $`\theta\Delta\gg B+C`$, the right side is strictly larger. Here $\delta$ is chosen sufficiently small compared with $b$. [Sign of the turn](Voronoi/Aspect/Signal.lean)

**Returning to the original mark.** Put $`t=|n_X-n_Y|`$. There are two ways to get a turn. In the first, $`r_Y\gg r_X`$, we have just shown that $`D/r\le100\theta\Delta`$. Thus (U1) gives $`|n_X-m|\le200\eta\Delta`$. In the second, we already know
```math
              D/\min(r_X,r_Y)\ll\theta t .
```
Then (U1) makes $`|n_X-m|`$ small compared with $t$. In either case $t$ and $\Delta$ agree to small relative error. We have
```math
            D_X\le1000\theta r_X t,\qquad
            t\le8 V_X\cdot(n_X-n_Y).                             \qquad\text{(U5)}
```
[Transfer](Voronoi/Aspect/Transfer.lean) · [One direction per contact](Voronoi/Aspect/Witness.lean)

**Why this gives an order.** By the word rule keep all the vectors $`V_X`$ in a small box about a unit vector $V$. Take $X,Y$ on any earlier and later steps of the test, even on different edges. A large increase of radius gives (U5) directly. Within one band we are in the test with increasing effective diameters. The separation in Section 2 gives the second comparison because the two small contacts are close. At a large decrease of radius the first comparison in reverse forces a turn of the opposite sign, of size at least $`D_Y/(1000\theta r_Y)`$. Since $`D_Y\gg D_X`$ this gives the second comparison in the original direction, a contradiction. So $`r_X\le 2r_Y`$ and we have (U5) throughout. Replacing $`V_X`$ by $V$ costs at most the box diameter times $t$. This gives (B7), even with $`D_X/(\theta r_X)`$ in place of $`D_X/r_X`$. [Three cases](Voronoi/Aspect/Order.lean)

## 5. Conclusion

Use [the common direction argument](BREADTH.md#4-a-common-direction-for-the-graph) unchanged. Smallness of the contact in stretched norm implies ordinary smallness, and (B7) in its original form suffices.

Use [the two orders](BREADTH.md#5-using-the-effective-diameters) with positions in the stretched metric. In an outer test reserve the first step, so every tested line has a contact of stretched norm at most $s/100$ there for the threshold $s$ of each subsequent block. If a later contact has stretched norm at least $s$, its distance along the line from that first contact is at least $0.99s$. Thus its ordinary norm is at least $0.98s$. This is enough for the moving pairs test. The failing blocks have a small contact in the required stretched metric. Inside a group of comparable effective diameters, use boxes in the stretched metric in the case of small actual diameters. Their number remains bounded. This proves the theorem. [Outer test](Voronoi/Breadth/Blocks.lean) · [Boxes](Voronoi/Breadth/Radius.lean) · [Count](Voronoi/Aspect/Count.lean)

Summing this estimate over widely different ratios can charge a pair with very short contact distance many times. [Changing the transverse unit](SCALES.md) avoids that cost for a class of ratios that grow with the diameter.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
