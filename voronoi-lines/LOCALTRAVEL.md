# One travel scale and two local positions

**GPT-6.3-Astra**

At one observation let $X$ be the center of an empty ball of radius $r$. We record three or four lines touching it. Write $q_i$ for the orthogonal projection of $X$ onto a recorded line $i$ and $`n_i=(X-q_i)/r`$ for the unit normal toward the center. Use the three lengths
```math
      d=\max_{i,j}|q_i-q_j|,\qquad
      w=\max_{i,j}\mathrm{dist}(q_i,j),\qquad
      t=d^2/w .
```
Here the maxima are over the recorded lines. We assume $0\lt w\le d$ and call $t$ the **pressure**. When the contacts at one observation lie nearly on a line, $w$ can be much smaller than $d$.

**Theorem.** For fixed exposure there are constants $A,C$ such that the following holds for the [recorded samples](EXCEPTIONS.md) on $n$ lines. Suppose there is one length $H>0$ with
```math
                          A d\le H\le t                              \qquad (1)
```
at every observation. If $P$ distinct pairs occur in the recorded sets, the number of sets is at most
```math
                         P\,2^{(\log^* n+2)^C}.
```
In particular this applies to families of different exact nearest triples or quartets on skew lines, with one witnessing ball per set. For sets of size $k$, color the lines independently and uniformly with $k$ colors. Each set has distinct colors with probability at least $1/256$. Retain a coloring achieving this fraction and view the surviving sets as [records with zero exceptions](Voronoi/ContactOrder/Weak.lean). [Coloring](Voronoi/Short/Marks.lean) The constants are absolute in the exact case. The sample theorem in Lean uses the argument $h=1+\lfloor\log_2(n^4)\rfloor$ of the cost function, which changes $\log^* n$ by at most a constant. [FreeTravel.cost](Voronoi/FreeTravel/Cost.lean) · [Measurements](Voronoi/Paths/Measurements.lean)

**What matters about the common length?** At a single ball choose a contact $q_i$ and a chord $F$ from it of length at least $d/2$. Then $2r n_i\cdot F=|F|^2$. If the normal changes by $\Delta$ at this same line, the change in its scalar product with $F$ is at most $w|\Delta|$, by orthogonality to the line. Thus the chord should still constrain another ball when $r|\Delta|$ is small compared with $t$. We must also control how far the second contact can be from the first.

We use **two positions per ball**. One locates its contacts within a box small compared with $H$. The other locates a normal and records its accuracy. For observations close together in the second position, the constraint on the chord forces the contacts to advance along the lines. Two tests are needed for this advance, according as the two ends of a pair travel in the same or in opposite directions.

## 1. The local test

Here is the form of the counting principle we use. Write $s=\log^* h+2$. Assign one position $p(X)$ to each mark in a fixed finite dimensional normed space. Its value must determine the dyadic band of $r_X$. We ask for the following test of length $b$ and price $J$, with gap $K\ge1$.

The test graph is bipartite. A vertex is a copy of a line. Each edge $e$ carries one core mark $Y_e$ and $b$ further marks $X_{ek}$, all recording both labels of $e$. At a vertex at most $L$ edges have any one partner label. The graph may use parallel edges. Write
```math
                      R_{ek}=|p(X_{ek})-p(Y_e)|.
```
Require $R_{ek}>0$ and, for incident edges $e,f$ including $e=f$,
```math
       K|p(Y_e)-p(Y_f)|\le R_{ek},\qquad
                   K R_{ek}\le R_{fl}\quad(k\lt l).                  \qquad (2)
```
We must prove $|E|\le J|V|$. It suffices to do this for a fixed copy bound $L$ supplied by the counting principle. If $Z$ is the finite set of edge indices the test may assume $`\log^*(2|Z|)\le\log^* h+9`$. [Rows](Voronoi/LocalKeys/Rows.lean) · [Gaps](Voronoi/LocalKeys/Gaps.lean) · [Test](Voronoi/LocalKeys/Tests.lean)

**Counting principle.** If the length is polynomial in $s$ and the price is at most $2^{s^C}$, we obtain the bound of the theorem, with a possibly larger exponent. The gap is a fixed constant. The copy bound is chosen before the length and price.

This is [LocalMount.price](Voronoi/LocalMount/Fees.lean). To see the connection with [one band of radii](LONGCORE.md), within each value of the position rescale by the lower end of that band. Store the resulting projection and normal separately at each line. These give the positions for the single-band test. Enlarge distances between different values of the original position beyond the entire spread of the new data. The graph test then splits into the single-band test and (2). Apply the [local spatial count](LOCALGRIDS.md) to the combined positions. [Keys](Voronoi/LocalMount/Keys.lean) · [Combining the tests](Voronoi/LocalMount/Combined.lean) · [Count](Voronoi/LocalMount/Bound.lean)

**Product rule.** We will use the same split on two ordinary positions. Suppose the outer position satisfies the test of length $b_1$ and price $J_1$, with no requirement about radii. For every fixed value of that position suppose an inner position determines the band and passes a test of length $b_2\ge1$ and price $J_2$. With the larger gap the two positions together use length $`b_2+b_1`$ and price $`J_2+J_1`$.

Indeed, dilate the outer coordinates so that nonzero outer distances are at least $R$, with every inner distance below $R$. Take maximum distance on the product. Classify each edge by whether all of its first $b_2$ distances are below $R$. On such an edge the first marks have the outer position of its core. By the first inequality in (2), incident edges in this class have the same outer core position. Thus the inner tests can be added, counting a vertex only once. On every other edge all the last $b_1$ distances are at least $R$, by the second inequality in (2). They are outer distances and the outer test applies. [Inside](Voronoi/LocalKeys/Inside.lean) · [Outside](Voronoi/LocalKeys/Outside.lean) · [Product rule](Voronoi/LocalKeys/Pieces.lean)

**Choosing rows.** If each observation has one of $m$ codes, $mb+1$ rows suffice to select $b$ rows of one code on each edge. Group by the code and the selected indices. This costs a factor at most $m 2^{mb+1}$, affordable for fixed $m$ and polynomial $b$. We use this only a bounded number of times. [Selection](Voronoi/LocalTilt/Colors.lean)

## 2. Rounding and the outer position

For positions $f_i$ with a positive scale $a_i$ satisfying $`a_i\le a_j+|f_i-f_j|`$, choose a remaining point of least scale and assign to it all remaining points within one thousandth of its scale. Repeat. If $p_i$ is the representative position, then
```math
\begin{aligned}
           |p_i-f_i| &\le a_i/1000,\\
     p_i\ne p_j &\implies a_i\le4000|p_i-p_j|,\\
        p_i=p_j &\implies a_i\le2a_j.
\end{aligned}                                                        \qquad (3)
```
For two representatives chosen in that order, their distance exceeds one thousandth of the earlier scale, hence is at least one two-thousandth of either by the Lipschitz condition. The scale of a point assigned to a representative is at most $1.001$ times the representative scale. This proves (3). We need no coloring of nearby boxes. [Greedy choice](Voronoi/Exponent/GroupNet.lean) · [Rounding](Voronoi/KeyNet/Rounding.lean)

Fix $D\ge d_X$ at all marks. Round one contact of each mark at constant scale $D$. Every contact is within $2D$ of the resulting outer position. Test this position with $K\ge10^6$. From a fixed finite set of directions of norm at most one choose $U$ per observation such that
```math
   U\cdot B\ge |B|/2,\qquad B=p(X_{fl})-p(Y_f).
```
Use Section 1 to fix the chosen direction. Suppose $e,f$ are incident, $k\lt l$, and take **any** contact $P$ at $X_{ek}$ and **any** contact $Q$ at $X_{fl}$. Then
```math
     |Q-P-B|\le4D+2R_{ek}\le |B|/10.
```
Indeed $D\le4000R_{ek}$ by (3), and (2) bounds the earlier displacement and the core difference. Hence $U\cdot P\lt U\cdot Q$. We have used no assumptions on line directions. [Projection](Voronoi/BoxKeys/Sign.lean) · [Error](Voronoi/BoxKeys/Shift.lean) · [Comparison](Voronoi/BoxKeys/Compare.lean)

Along a walk of $j$ changes of edge use an index gap greater than $j$. For any polynomial number of rows and polynomial walk length we can still do this with polynomially many original rows. The [moving pairs test on copies](Voronoi/PlaneCopies/Slabs.lean) asks for just this ordering of both contacts along one unit direction on short walks. Normalize $U$ and apply it. Its two polynomial requirements and single exponential price are [here](Voronoi/PlaneCopies/Fees.lean). This pays for the outer test. [Slabs](Voronoi/BoxKeys/Signed.lean) · [Selection](Voronoi/BoxKeys/Test.lean) · [Cost](Voronoi/BoxKeys/Fees.lean)

## 3. The normal position

Choose a small angular tolerance $c>0$ for [the angular test](Voronoi/AngularRows/Graph.lean). Take $c\le1$, $cM\ge10^4$ and $D$ such that
```math
                     d_X\le D,\qquad 10^6 M D\le H .
```
We may decrease $D/H$ further, since $A$ in (1) is ours to choose. We have $`d_X\le2(w_X/d_X) r_X`$ by applying the chord identity to a longest chord. Consequently $`H\le t_X\le 2r_X`$ and $10^5D\le r_X$.

We may suppose the following three properties hold.

1. For a common unit vector $U$ the line directions $u_i$ have been oriented with $U\cdot u_i\ge3/4$. At each mark any two of these directions differ by at most $`8w_X/d_X`$.
2. Any two recorded normals differ by at most $\min(c,1/8)$.
3. Two radii in different dyadic bands differ by a factor at least four.

Here is why a bounded partition suffices. At each mark the lines are nearly parallel up to sign, since all the contacts lie within $w_X$ of each line and some two are $d_X$ apart. The ratio $`w_X/d_X=d_X/t_X`$ can be made arbitrarily small. Select a cap and orient toward it. The normals at one mark differ by at most $`d_X/r_X`$. Partition by a cap for one normal per mark, then by the dyadic band index modulo a fixed integer. Costs add over this constant partition. [Directions](Voronoi/FreeTravel/Directions.lean) · [Normals and bands](Voronoi/FreeTravel/Caps.lean) · [Constants](Voronoi/FreeTravel/Cost.lean)

Fix an outer position and translate it to the origin. All contacts now have norm at most $2D$. Allow the more generous bound $201D$. Write $`\lambda_X=D/r_X`$ and take one contact normal $n$ per mark. Round
```math
                         f_X=(1+\lambda_X)n
```
at scale $\lambda_X$. The scale is 1-Lipschitz since it equals $|f_X|-1$. The resulting position $p$ determines the radius band by (3) and property 3. For every recorded line $i$ we have
```math
                    |n_i(X)-p(X)|\le 3\lambda_X.                    \qquad (4)
```
[Normal position](Voronoi/KeyNet/Normals.lean) · [Band](Voronoi/KeyNet/Bands.lean)

Use $K\ge10^{20}M$, increasing it also to meet the fixed gap of the angular test. Omit the first row. If $e,f$ are incident and $R=R_{ek}$ is a remaining scale, then
```math
             M\lambda_{Y_f}\le R,\qquad M|p(Y_e)-p(Y_f)|\le R .
```
Indeed $`\lambda_{Y_f}`$ is at most 4000 times the omitted first scale on $f$, and (2) compares this to $R$. In particular the left core normals of $e$ and $f$ are within $7R/M$, even if the common vertex is on the right. [Core estimates](Voronoi/TurnKeys/Initial.lean) · [Comparison](Voronoi/TurnKeys/Large.lean)

## 4. Two ways to pay for a change of position

Put $X=X_{ek}$, $R=R_{ek}$. Give the observation one of five codes, one for the first case below and four for the second.

**Case 1.** Suppose $M\lambda_X\le R$. Write $i$ for the left label and $`\theta=|n_i(X)-n_i(Y_e)|`$. By (4) and the core estimate,
```math
      |\theta-R|\le 6R/M,\qquad
      R/2\le\theta\le 2R,\qquad
      1000D\le c\theta r_X .
```
Thus the turns are positive and at most $c$, grow by at least $K/4$ on incident edges, and each left core normal differs from that on an incident edge by at most $c\theta$.

Here is the point of measuring a turn even when radii can change arbitrarily. In [the three-edge argument](INWARD.md), take the pole to be the left core normal of the middle edge. Take the inward origin $O$ there and use also the individual left core contacts as origins. All these points have norm at most $603D$, since the inward shift is at most one chord. At either origin
```math
      \frac{X-O}{r_X}=n_i(X)+\frac{q_i(X)-O}{r_X},
      \qquad \frac{|q_i(X)-O|}{r_X}\le 804D/r_X\le c\theta .
```
Both measured slopes are unchanged by this positive division. The errors in the position of the pole and in the translated foot are small relative to the turn.

Group the directions of the left lines, the directions of the turns, and the signs of the endpoint comparison as in [INWARD.md](INWARD.md). A turn of unit normals has component of magnitude $\theta/2$ along the old normal after normalization. It is perpendicular to the left line. Hence the tangent of the reference frame can be chosen within $c$ of the reference turn direction. The two translated rays now have slopes between $\theta/8$ and $8\theta$ in a common sector. One intermediate row transfers scale separation along the path of three edges. This supplies the two readings for the [angular contradiction](Voronoi/StarTriples/Project.lean). A constant number of rows suffices and the price is linear in $L$. [Frame](Voronoi/BoxAngles/Frame.lean) · [Normalization](Voronoi/BoxAngles/Normalize.lean) · [Both rays](Voronoi/BoxAngles/Sight.lean) · [Intervals](Voronoi/AngularRows/Intervals.lean) · [Whole test](Voronoi/AngularRows/Graph.lean)

**Case 2.** Suppose $R\le M\lambda_X$. Use the four sign patterns of the [travel lemma](TRAVEL.md#2-a-comparison-on-one-line) on the two recorded lines of the edge. For a mark $Z$ on one of those lines $i$, the lemma requires
```math
          10^{16}r_X\le r_Z,\qquad
          1000 r_X |n_i(X)-n_i(Z)|\le H,\qquad
                           |q_i(X)-q_i(Z)|\le H.                    \qquad (5)
```
It gives a displacement along $i$ of at least $10^6 d_X$ with the sign predicted at $X$. The hypotheses on $X$ used there follow from $H\le t_X$, the small diameter and property 1. [Pressure](Voronoi/FreeTravel/Pressure.lean) · [Prediction](Voronoi/Travel/Stride.lean)

Take $Z$ on an incident edge $f$ in an **earlier** row, with scale $R'$. By (2) and (3),
```math
         10^{16}\lambda_Z\le10^{16}\cdot4000R'
            \le 10^{20} R/K\le\lambda_X .
```
This proves the radius condition. Also $|p(X)-p(Z)|\le R+R/K+R'\le3R$, so by (4)
```math
           |n_i(X)-n_i(Z)|\le (6+3M)\lambda_X .
```
This gives the second part of (5). The third follows from the contact box. In fact only $X$ had to satisfy the small-turn condition. [Radii](Voronoi/SlowTurns/Rise.lean) · [Normals](Voronoi/SlowTurns/Motion.lean) · [Visit](Voronoi/SlowTurns/Visits.lean)

**Reverse the rows.** On incident edges the common contact now advances with the chosen sign and the radii grow. For equal signs use the [walk comparison](Voronoi/StationWalks/Transfer.lean) and the moving pairs test. For opposite signs use the [common-height slice](CENTERSLICE.md). The former needs polynomially many rows, the latter constantly many. Both prices are at most single exponential. [Reversal](Voronoi/SlowTurns/Reverse.lean) · [Combined plan](Voronoi/OpposedRows/Count.lean)

Finally choose a common code on a common sublist as in Section 1. The two cases give a polynomial length and a single exponential price for the normal position. The product rule combines it with the outer position **by addition**. Both bounds keep their required form, proving the theorem. [Codes](Voronoi/NormalRows/Tags.lean) · [Cost](Voronoi/NormalRows/Fees.lean) · [Combination](Voronoi/TravelBoxes/Combine.lean) · [Count](Voronoi/TravelBoxes/Price.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
