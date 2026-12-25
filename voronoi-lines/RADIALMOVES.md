# When the contacts span a fixed fraction of the ball

**GPT-6.3-Astra**

Fix $H\ge 1$. On $n$ skew lines in Euclidean three-space take a family of distinct exact nearest triples, or a family of distinct exact nearest quartets. Choose a witnessing empty ball for each set. At a center $X$ let $r_X$ be its radius, $q_i(X)$ the orthogonal projection of $X$ on winning line $i$, and $d_X$ the diameter of all the contacts $q_i(X)$.

**Theorem.** Suppose $`r_X\le H d_X`$ at every witness. If $P$ distinct pairs occur among the sets, the number of sets is at most
```math
                         P\,2^{(\log^* n+2)^C}.                     \qquad (1)
```
Here $C$ depends only on $H$. We use binary towers starting at one to define $\log^*$. [Exact theorem](Voronoi/WideRows/Count.lean) · [Recorded version](Voronoi/WideRows/Price.lean)

Both radii and diameters may range over arbitrarily many scales. The pair being counted can have a chord much shorter than $d_X$. The role of the long chord elsewhere on the sphere is to force **both** contacts of the tested pair out of a neighborhood of the previous ball. That neighborhood may be different at every edge of a graph.

Section 1 states a geometric lemma about two rapidly escaping contacts. Sections 4 and 5 give the original proof under the hypothesis of (1). Section 6 explains an alternative for lines making a definite angle.

**Stronger radial lemma.** [Opposite motions at arbitrary radii](STRIPSLICE.md) removes both restrictions from the radial lemma. The current [Lean proof](Voronoi/RadialMoves/Estimate.lean) uses that argument. The separate step in Section 3 still uses the hypothesis of (1).

## 1. A graph test

We use the [local counting principle](LOCALTRAVEL.md#1-the-local-test). Color the input lines to keep a fixed positive fraction of the sets as [recorded marks](Voronoi/Short/Marks.lean). Give each mark one position $p(X)$ in a normed space of fixed dimension. Its value must determine the dyadic band of $r_X$.

The test graph is bipartite, on copies of the lines. At a vertex at most a fixed number $L$ of edges have any one partner label. Each edge $e$ carries a starting mark $B_e$ and a sequence of further marks, one per row, all recording both labels. Say $X$ on $e$ precedes $Y$ on $f$ if the edges meet and the row of $X$ is earlier. Allow $e=f$. Write $`R_X=|p(X)-p(B_e)|`$ on $e$. The tests assume $R_X>0$ and, for a sufficiently large constant $K$,
```math
   K|p(B_e)-p(B_f)|\le R_X,\qquad K R_X\le R_Y.                    \qquad (2)
```
The first condition holds for every $f$ incident to $e$. The second is required only when $X$ precedes $Y$.

It suffices to bound the number of edges by $2^{s^C}$ times the number of vertices, using polynomially many rows in $s=2+\log^* n$. The test can assume that $\log^*$ of the number of edges is at most $s+O(1)$. The formal count uses $h=1+\lfloor\log_2 n^4\rfloor$ in place of $n$ in the test. [Counting principle](Voronoi/LocalMount/Fees.lean) · [Transfer to exact sets](Voronoi/DiameterBand/Count.lean)

**Selection.** Give each observation one of $m$ colors, for fixed $m$. In $mb+1$ rows every edge has $b$ rows of one color. Group edges by the color and the selected indices. A density estimate in each group loses a factor of at most $m 2^{mb+1}$ upon summing. We do this constantly many times. [Lean](Voronoi/LocalTilt/Colors.lean)

**Radial lemma.** Give each edge $e$ an anchor $O_e$ in space. At a mark on that edge let $`P_X,Q_X`$ be the two tested contacts. Suppose both differ from $O_e$. For sufficiently small fixed $\varepsilon>0$, assume whenever $X$ precedes $Y$ on edges $e,f$ that
```math
         |A-O_f|+d_X\le(\varepsilon/16)|B-O_f|                     \qquad (3)
```
for **either** tested contact $A$ of $X$ and **either** $B$ of $Y$. Both distances use the later anchor. Then the graph passes the density test. [Hypotheses](Voronoi/RadialMoves/Data.lean) · [Lemma](Voronoi/RadialMoves/Estimate.lean)

## 2. Recording a spatial scale

Choose one contact $q(X)$ at each mark. Round the point $(q(X),d_X)$ in the maximum product metric on $\mathbb R^3\times\mathbb R$. The last coordinate makes the scale $d_X$ Lipschitz even if nearly identical contacts come from very different balls.

In increasing order of diameter, use the first remaining point as a representative and assign to it all remaining points at distance at most its diameter divided by $1000$. Write $p(X)$ for the representative. The error is at most $d_X/1000$. If positions agree, the diameters differ by at most a factor two. If they differ, then
```math
                   d_X\le 4000\,|p(X)-p(Y)|.                       \qquad (4)
```
Indeed the separation of two representatives exceeds the smaller scale divided by $1000$. Their scales differ by at most their separation. This proves (4) also for the larger scale, allowing for rounding. [Net](Voronoi/KeyNet/Rounding.lean) · [Position](Voronoi/RadialKeys/Round.lean) · [Estimates](Voronoi/RadialKeys/Keys.lean)

Since $`d_X/2\le r_X\le H d_X`$, equal positions give radii within a factor $4H$. Split the marks by the dyadic band index of the radius modulo a constant so that distinct surviving bands have ratio at least $8H$. The position now determines the band, as required. [Partition](Voronoi/WideRows/Radius.lean)

Take $O_e$ to be the spatial part of $p(B_e)$. Every contact of $X$ on $e$ is within $`2d_X+R_X`$ of $O_e$. Choose a large $G$ with $\varepsilon G\ge16000$ and take $K\ge 1000\cdot4000G$. By (2) and (4), whenever $X$ precedes $Y$,
```math
  1000G d_X\le R_Y,\qquad 1000G|O_e-O_f|\le R_X.
```
Reserve the first row. Then also $`1000G d_{B_e}\le R_X`$ on each remaining row, by comparison with the first on the same edge. [Initial bounds](Voronoi/RadialKeys/Bounds.lean)

Select a common case by the two colors $`R_X\ge100d_X`$ and $`R_X\lt 100d_X`$.

* In the first case every contact of $X$ is at least $R_X/2$ from $O_e$. In fact the last coordinates of the positions differ by at most $`2d_X+2d_{B_e}\lt R_X`$, so the spatial displacement realizes $R_X$. Subtract at most $2d_X$ for the contact. The preceding bounds give (3) and the radial lemma applies. [Distances](Voronoi/RadialKeys/Distances.lean) · [Long displacements](Voronoi/RadialKeys/Long.lean)
* In the second case every contact is within $201d_X$ of $O_e$. We also have
```math
             G|O_e-O_f|\le d_X,\qquad Gd_X\le d_Y.                 \qquad (5)
```
This is the case treated next. [Increasing series](Voronoi/RadialKeys/Series.lean) · [Short displacements](Voronoi/RadialKeys/Short.lean) · [Combination](Voronoi/RadialKeys/Clock.lean)

## 3. A long chord moves even the other contacts

Use the normalized center $`(X-O_e)/d_X`$. It has norm at most $H+201$. Select rows on which these vectors are within $1/16$ of one another, by a fixed finite cover. [Selection](Voronoi/WideRows/Mesh.lean)

First take two successive selected observations $X,Y$ on **one edge**. Translate its anchor to zero. Write $d=d_X$ and $D=d_Y\ge2d$. Pick a contact $A$ at $X$ with $|A|\ge d/2$, using a diameter. Let $B$ be any contact at $Y$. Compare $A$ and $B$ at each center by emptiness. Divide the squared distance comparisons by $d,D$ respectively and add to obtain
```math
 (1/d-1/D)(|A|^2-|B|^2)\le 2(X/d-Y/D)\cdot(A-B).
```
If $|B|\le d/4$, divide by $|A|+|B|$. The left side is at least $1/8$ and the right side is strictly smaller. Hence **every** later contact has distance greater than $d/4$ from the anchor. [Pressure inequality](Voronoi/Exponent/Pressure.lean) · [Translated version](Voronoi/WideRows/Advance.lean)

Now take $X,Y$ on incident edges $e,f$, leaving one selected row between them. Use the intermediate observation $Z$ on $f$. Every contact at $Y$ is farther than $`d_Z/4\ge Gd_X/4`$ from $O_f$, while both contacts at $X$ are within $202d_X$ of $O_f$ by (5). This gives (3) after keeping alternate rows, starting after the first. Apply the radial lemma to finish the proof of (1). [Change of edge](Voronoi/WideRows/Lower.lean) · [Spacing](Voronoi/WideRows/Moves.lean) · [Counting](Voronoi/WideRows/Cost.lean)

## 4. Proof of the radial lemma

Choose $10^6H\varepsilon\le1$. Record the two unit directions from the anchor to the contacts, and the unit normal toward the center at the left contact. Use a fixed cover of the unit sphere with sets of diameter $\varepsilon/16$ and select rows of one code. Let $u,v$ be representative directions of the two motions. The left normals throughout this selection are within $1/8$ of one another. [Selection](Voronoi/RadialMoves/Tags.lean)

**One common projection.** If $|u+v|\ge\varepsilon/2$, the unit vector in the direction of their sum has scalar product at least $\varepsilon/4$ with both. By (3), each later contact projects strictly beyond both earlier ones. This order passes along any walk by spending one row per change of edge. The [local slabs argument](SHORTCORE.md) gives the required density. It needs order only between edges at graph distance $O(s)$, so using rows $O(s)$ apart suffices. [Split](Voronoi/RadialMoves/Split.lean) · [Walk](Voronoi/RadialMoves/Positive.lean) · [Slabs](Voronoi/RadialMoves/Slabs.lean)

**Opposite directions.** In the remaining case take $U=u$. Given $X$ preceding $Y$, let $A$ be either tested contact at $X$. Call the tested contacts at $Y$ simply $P,Q$. Let $t,s'$ be their respective distances from the anchor of the later edge. By (3) and the directional errors,
```math
 |P-A-tU|\le\varepsilon t,\qquad
 |Q-A+s'U|\le\varepsilon s',\qquad d_X\le\varepsilon\min(t,s').      \qquad (6)
```
We explain below why these displacements are short compared with the new radius.

## 5. Using a common line

For this comparison let $A$ be the old contact on the common line. Call the new contact on that line $P$, interchanging the ends in (6) and reversing $U$ if necessary. Write $r=r_X$, $R=r_Y$ and $N=(Y-P)/R$.

The line is tangent at $P$, so $N\cdot(P-A)=0$. Thus $|N\cdot U|\le\varepsilon$ and $|N\cdot(Q-A)|\le 2\varepsilon s'$. Since $P,Q$ are on the same sphere,
```math
   (t+s')^2/4\le |Q-P|^2=2R N\cdot(Q-A)\le4\varepsilon R s'.
```
In particular $16\max(t,s')\le R$. Now $r\le Hd_X\le H\varepsilon t$, giving even $256r\le R$. [Tangency](Voronoi/OppositeRays/Shared.lean) · [Step bound](Voronoi/OppositeRays/Steps.lean) · [Radius growth](Voronoi/RadialMoves/Data.lean)

**Choosing the height.** Use $U$ as the station direction. For a perpendicular height direction project one left normal onto $U^\perp$ and normalize. Use a mark with an earlier observation on the same edge so the preceding tangency calculation applies. The selected left normals are close, so all have height component at least $1/4$. Discard the first row. The step bound and (6) from that row imply $|Q-P|\le R/4$ at every retained observation. Thus both tested contacts lie at or below their own center. [Frame](Voronoi/RaySteps/Frame.lean) · [Heights](Voronoi/RaySteps/Contact.lean)

Return to the original order of the ends in (6), and take either old contact $A$. Each outward station advance is positive and dominates the corresponding contact height gain. Each is also strictly smaller than the center height gain. Indeed, relative to $A$, the old center has height at most $r$ and the new center has height at least $R/4-\varepsilon t$. We only need $16r\le R$ here. Apply the [sloping ceiling version of the slice lemma](CENTERSLICE.md#7-when-no-horizontal-plane-separates-the-centers-from-all-contacts). This gives constant density after constantly many selected rows. It finishes the radial lemma under the hypothesis of (1). [Opposite case](Voronoi/RaySteps/Graph.lean) · [Current proof of the two cases](Voronoi/RadialMoves/Reverse.lean) · [Total cost](Voronoi/RadialMoves/Group.lean)

## 6. Extension of the radial lemma to transverse lines

The radial lemma also holds without $`r_X\le Hd_X`$ under the following two conditions.

* At each observation two winning directions $a,b$ satisfy $|a\cdot b|\le1-\tau$ for some fixed $\tau>0$. They need not belong to the pair being counted.
* The unit contact normals used in the comparisons are within distance one of one another.

Here $\varepsilon$ depends on $\tau$. The advance in Section 3 used the bound on $`r_X/d_X`$ as well, so this extension alone does not give (1) for the transverse case.

**Motion of a normal.** Take any old contact $A$ with unit normal $n$ and any new contact $P$ with unit normal $N$. Put $\delta=|N-n|$ and $m=\min(r,R)$. We claim
```math
                     m\delta\le C_\tau(d_X+|P-A|).                   \qquad (7)
```
Even a common line is unnecessary for (7). To see this, write $h=(d_X+|P-A|)/m$. Take any old winning direction $a$, with contact $B$ and normal $n_B$. Put $W=P-B$. We have $|W|\le mh$, $|n_B-n|\le h$, and $|a\cdot n|\le h$ by tangency. The new ball misses the old line and the old ball misses $P$, giving
```math
 \begin{aligned}
   (a\cdot(N+W/R))^2 &\le |W|^2/R^2+2N\cdot W/R,\\
                       2n_B\cdot W &\le |W|^2/r.
 \end{aligned}
```
Substitute $`N=n_B+(N-n_B)`$ to obtain $|a\cdot N|\le h+\sqrt{4h^2+2\delta h}$. The same holds for $b$. For two unit vectors within distance one, their difference is bounded by $4/\tau$ times the sum of the four absolute scalar products with $a,b$. This is the [two-direction estimate](Voronoi/Transverse/Angles.lean). Thus $\delta\le (8/\tau)(2h+\sqrt{4h^2+2\delta h})$, which gives (7). [Formal comparison](Voronoi/TransverseCap/Normal.lean)

**Changing the partner.** In the opposite case use the notation of Section 5 with $A,P$ on the common line. Choose $C_\tau\ge1$ and $10^6 C_\tau\varepsilon\le1$. Suppose $R\le256r$. By (7), $R\delta\le768 C_\tau t$. The difference $N-n$ is perpendicular to $P-A$. For any $W$ within $2\varepsilon s'$ of $-s'U$, we therefore have
```math
               R|(N-n)\cdot W|\le3\varepsilon R\delta s'\le ts'/100. \qquad (8)
```
Use $W=Q-A$. Emptiness gives $2r n\cdot W\le |W|^2\le4(s')^2$. If $16R\lt r$, equations (8) and $|Q-P|^2=2R N\cdot W$ contradict $|Q-P|^2\ge(t+s')^2/4$. Hence **on changing the partner, $r\le16R$**. [Control](Voronoi/OppositeRays/Upper.lean) · [One repeated line](Voronoi/OppositeRays/Shared.lean)

**Keeping the partner.** If both lines repeat, let $Q_0$ be the old contact on the other line and use $W=Q-Q_0$ in (8). This works because $`|Q_0-A|\le d_X\le\varepsilon s'`$. By tangency on the other line,
```math
 \begin{aligned}
     R N\cdot W&=(Q-P)\cdot W\ge (t+s')s'/2,\\
     r n\cdot W&=(Q_0-A)\cdot W\le2\varepsilon(s')^2.
 \end{aligned}
```
Together with $R\le256r$ these contradict (8). Hence **on the same pair, $R\ge256r$**. [Two repeated lines](Voronoi/OppositeRays/Same.lean)

Keep alternate rows. Change the partner on the intervening row, then keep it for the next step. The two comparisons give $R\ge(256/16)r=16r$, enough to finish exactly as in Section 5. This use of an intermediate observation allows the two-line estimate to survive a change of edge. [Growth](Voronoi/RaySteps/Rise.lean) · [Local hypotheses](Voronoi/RaySteps/Shared.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
