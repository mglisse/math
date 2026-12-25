# Opposite motions at arbitrary radii

**GPT-6.3-Astra**

Suppose the two points of tangency of an empty ball move rapidly away from a small region, in nearly opposite directions. How can we use several such observations if the radius is free to increase or decrease?

The [earlier construction](CENTERSLICE.md) drew paths using an intermediate center height. Here we slice the **lifted chords between contacts**. The resulting paths end on a curved boundary. Continuing them along their own lines takes them to the two straight sides of a strip. The main point is to keep these continuations clear of the drawing. The slope of a supporting plane gives precisely the clearance we need.

We first prove a small geometric lemma that can be used independently of the counting problem.

## 1. Two groups of lines

Take two disjoint finite lists of labeled lines in Euclidean three-space and some pairs $ij$ with one label in each list. Use at most $q$ labels on each side. In each row, for each pair, choose a center $X$ whose **only** nearest lines in the lists are $i,j$. Let $P,Q$ be its orthogonal projections onto them. Each pair gets its own center in each row.

Take an origin $O$ and orthonormal directions $U,T,N$. Write $s,y,z$ for the coordinates along them. Project along $N$ onto the $(y,s)$ plane. We refer to $s$ as station and $z$ as height. Assume
```math
                  s(P)>0,\qquad s(Q) < 0.
```
For either contact $A$ write $a=|s(A)|$ for its outward distance. Assume
```math
              |A-O| < 2a,\qquad 256|z(A)| < a < z(X).             \qquad (1)
```
Every outward distance on a later row must exceed $1000$ times **every** outward distance on an earlier row.

**Strip lemma.** With sufficiently many rows, depending only on $q$, there is an order of the pairs in which all pairs using any one label are consecutive. This holds on both sides at once. [Assumptions](Voronoi/BeamRows/Rows.lean) · [Strict pairs](Voronoi/BeamRows/Strict.lean) · [Consecutive blocks](Voronoi/StripPaths/Drawing.lean)

To get such an order we will join the two sides of a strip by paths. One endpoint depends only on the first label and the other only on the second. Paths for pairs with no common label must be disjoint. They may loop or reverse direction.

## 2. Choosing a scale

For one pair consider the space of centers obeying the exact nearest condition, the two signs and (1). Orthogonal projections are affine functions of the center. Thus these are polynomial sign conditions of bounded number and degree. The number of path components is bounded in terms of $q$ alone. The bound also follows from the [uniform real algebra lemma](Voronoi/BeamRows/Codes.lean) used in the formal proof.

Record a component for every pair. Keep $2q^2+2$ rows with identical records by pigeonholing. For each pair we can now move the center continuously from its first to its last retained observation, preserving the conditions. There is no need to synchronize these motions.

For each retained row except the last, consider as a candidate $L$ one hundred times its largest outward distance. The candidate intervals $[L/4,2L]$ are disjoint. Each used line has a nonzero station component, as seen by comparing the first and last observations. Its projection is the graph of an affine function of station. On each side, any two such graphs either coincide or meet in at most one station. Choose a candidate whose interval of outward distances contains no isolated meeting on either side. There are fewer than $2q^2+1$ pairs to avoid. We will handle coincident projections in Section 4.

For every pair, both initial outward distances are at most $L/100$, and both final distances are at least $4L$. [Scale selection](Voronoi/BeamRows/Scale.lean) · [Avoiding meetings](Voronoi/SideRails/Scale.lean)

## 3. Slicing the chords

Lift a point $A$ to height
```math
      H(A)=|A-O|^2+2Lz(A)=|A-O+LN|^2-L^2.
```
The quadratic term turns an empty ball into an affine supporting plane. The linear term tilts this plane, so it rises in the $N$ direction and its slope will dominate that of the lift along our short continuations.

At a center $X$ of radius $r_X$, the affine function
```math
                   F_X(A)=H(A)+r_X^2-|A-X|^2                       \qquad (2)
```
is at most $H$ on every tested line, with equality only at $P,Q$. Its slope in the $N$ direction is $2(z(X)+L)$. [Lift](Voronoi/TiltedLevel/Lift.lean) · [Support](Voronoi/TiltedLevel/Power.lean)

Along the motion of the center, join $(P,H(P))$ to $(Q,H(Q))$ by a straight segment. Both ends start below level $L^2$ and finish above it by (1). The slice at $L^2$ contains a continuous path from one contact to the other, possibly at different times.

Indeed, take the first time both ends are at least at this level. If both equal it, use the whole segment. Otherwise go back to the last time the higher end was at the level. Between these times it stays above, and the other end stays below. The intersection with the level moves continuously from one end to the other. [Interpolation](Voronoi/Exponent/LiftedSlice.lean) · [Application](Voronoi/RailSlice/Interpolate.lean)

Write $R$ for a point of this path in the original three coordinates. At its supporting center,
```math
                H(R)\le L^2=F_X(R),\quad |s(R)| < 2L,
                    \quad z(X)>L/4.                               \qquad (3)
```
The first assertion follows by convexity of $H$ and affinity of $F_X$. The second follows by completing the square in $H$. For the third, at least one endpoint has lift at least $L^2$. By (1) any contact with outward distance at most $L/4$ would have smaller lift. [Chords](Voronoi/TiltedLevel/Chord.lean) · [Bounds](Voronoi/TiltedLevel/Level.lean)

**Disjointness.** If the labels of another pair are both different, its path point $R'$ has $F_X(R') < L^2$, by strictness at both ends of its lifted chord. If $R,R'$ project to the same point, the positive slope of $F_X$ gives $z(R') < z(R)$. Interchanging the pairs gives the reverse inequality. [Projection](Voronoi/TiltedLevel/Project.lean)

## 4. Straightening the boundary

The path ends at contacts on the level $H=L^2$. Let $A$ be one of them. By (1) and (3),
```math
              L/4 < |s(A)| < 2L,\qquad |z(A)|\le L/100 .
```
Extend from $A$ along its own line, out to station $2L$ or $-2L$ on its side. All paths using the same label now have exactly the same endpoint there.

Let $W$ be any point of this extension strictly beyond $A$. Then
```math
                      H(W)>L^2,\qquad |z(W)|\le L/4 .              \qquad (4)
```
Indeed the initial contact $A_0$ on this line has smaller lift and outward distance at most $L/100$. Convexity on $[A_0,W]$ gives the strict inequality. Both $A_0,A$ have absolute height at most $L/100$. The ratio $`|W-A_0|/|A-A_0|`$ is at most $10$ by the station bounds, proving (4). [Continuation](Voronoi/SideRails/Continue.lean) · [Bounds](Voronoi/SideRails/Extend.lean)

**Clearance.** Suppose $W$ projects to a point on any of the original paths, say the projection of $R$ in (3). Since $`H(W)>H(R)`$ and $z(W)>-L$, completing the square gives $`z(W)>z(R)`$. Set $\Delta=z(W)-z(R)$. By (3) and (4),
```math
 \begin{aligned}
 F_X(W)-L^2 &= 2(z(X)+L)\Delta\\
            &> (z(W)+z(R)+2L)\Delta\\
            &= H(W)-H(R)\ \ge\ H(W)-L^2 .
 \end{aligned}
```
This contradicts (2) on the line containing $W$. This argument works even if the two pairs have a common label. [Strict clearance](Voronoi/TiltedLevel/Project.lean)

Extensions on opposite sides have opposite station signs. On the same side, the choice of $L$ excludes intersections between distinct projected lines. Suppose two different labels used on that side had identical projected lines. At unequal terminal stations the farther terminal would project onto the nearer continuation, already excluded. At equal stations the two terminals would project together. The disjointness argument in Section 3 applies at those terminals even if the other labels agree, since each terminal is itself a contact on a line missing from the other pair. [Terminals](Voronoi/SideRails/Terminal.lean) · [Separation](Voronoi/SideRails/Separate.lean)

We have our paths in the strip $-2L\le s\le 2L$. Distinct labels on each side have distinct boundary points. Two pairs differing on both sides must have their boundary points in the same $y$ order on the two sides, by planar crossing. Sort by the **sum** of the two boundary $y$ coordinates. For each side, any strict comparison on that side agrees with this order, including when the other label is shared. Thus every label has a single block. [Drawing](Voronoi/RailSlice/Blocks.lean) · [Planar crossing](Voronoi/StripPaths/Compare.lean) · [Conclusion](Voronoi/RailSlice/Pass.lean)

## 5. From two opposite motions to a sparse graph

Use the [graph test](RADIALMOVES.md#1-a-graph-test) on copies of lines with at most $M$ copies of any partner at one vertex. Each edge has one observation per row, testing two of the contacts of a recorded mark. Write $c_X$ for the distance between just the two tested contacts. The unit normals from the first tested contacts towards the centers have diameter at most $1/8$.

Fix a unit vector $U$ and $0 < \varepsilon\le 10^{-6}$. Whenever an observation at $X$ precedes one at $Y$ on incident edges, take either tested contact $A$ at $X$ and the two tested contacts $P,Q$ at $Y$. Assume
```math
 |P-A-tU|\le\varepsilon t,\qquad |Q-A+uU|\le\varepsilon u,                               \qquad (5)
```
where $t,u>0$ depend only on the observation at $Y$. Comparisons include two rows of the same edge. Apply the triangle inequality to the errors for the two choices of $A$. The common later contact cancels, so $c_X\le2\varepsilon\min(t,u)$. This is all the control we need on the earlier configuration. [Chord bound](Voronoi/RaySteps/Data.lean)

**Opposite motions lemma.** For a sufficiently large constant number of rows, depending only on the exposure parameter, the graph has at most $32(M+1)^2$ edges per vertex on average, counting each edge once. [Hypotheses](Voronoi/RaySteps/Data.lean) · [Theorem](Voronoi/OpenRays/Graph.lean)

Only tests of at most six edges are needed. Any two edges in such a test are connected by at most four changes of edge at common vertices.

* After the first row, (5) gives $\max(t,u)\le 2|P-Q|=2c_Y$. Taking $A$ on the repeated first line of the same edge, tangency gives $16\max(t,u)\le r_Y$ by the [short step calculation](RADIALMOVES.md#5-using-a-common-line). Project one such first normal onto $U^\perp$ and normalize to get $N$. The normal is nearly perpendicular to $U$ by (5), so every first normal has scalar product at least $1/4$ with $N$. [Step](Voronoi/OppositeRays/Steps.lean) · [Frame](Voronoi/RaySteps/Frame.lean)
* Along a walk of $k$ changes, use a row gap greater than $k$. Starting at the first contact, (5) holds with error $10^{-4}$ and $10^5c_X\le\min(t,u)$. For the induction, stop at an intermediate first contact on the penultimate edge. Its displacement from the start is at most twice its own step, hence at most four times its tested chord length. This is at most $8\varepsilon$ times either final step by (5). Add the final error. The same inequalities propagate the chord bound. [Walk](Voronoi/OpenRays/Walk.lean)
* Reserve a first contact on one edge as $O$, and use rows spaced at least five apart. Relative to $O$ each outward distance is between half and twice the corresponding step and the absolute height is at most $10^{-4}$ times that step. The new center has height at least $z(P)+r_Y/4$, so (1) holds. The chord bound along walks gives the factor $1000$ between rows. [View](Voronoi/OpenRays/View.lean) · [Selection](Voronoi/OpenRays/Pick.lean)

The tested labels have two distinct fixed roles. A record appearing on two rows would have the same first contact on both, contradicting the outward gaps. Thus the usual [bounded exposure reduction](Voronoi/BeamRows/Recorded.lean) discards only a bounded number of rows. Perturb the remaining observations simultaneously to strict wins on the tested lists, preserving all the strict inequalities. Apply the strip lemma. [Test](Voronoi/BeamRows/Test.lean)

To finish, separate copies at each vertex by partner number and split by the two roles. If three spokes at a second-side vertex each continue through their first-side vertex to another edge, take the three spokes and one continuation each. These six edges meet the walk condition above. Each first-side label of the three spokes must occur inside and outside the block of the central label. Each must therefore occupy one end of that block. Three distinct labels cannot do this. Charging continuing spokes to their second end and all others to their first gives the stated bound. [Details of the charge](CENTERSLICE.md#6-counting-copies) · [Small tests](Voronoi/OpenRays/Small.lean)

## 6. Consequence for general motions

The [radial lemma](RADIALMOVES.md#1-a-graph-test) now holds with an absolute separation constant, for all radii and angles. Recall its hypothesis. Give each edge $e$ an anchor $O_e$ different from its tested contacts. For $X$ preceding $Y$ on incident edges $e,f$ and any tested contacts $A,B$ there, assume
```math
                    |A-O_f|\le(\varepsilon/16)|B-O_f|.
```
No other contact at $X$ enters this inequality. Use a fixed small $\varepsilon$. Group by the two directions of displacement from the anchors and by first normals as in [Section 4 of the earlier argument](RADIALMOVES.md#4-proof-of-the-radial-lemma). If the sum of the two representative unit directions has length at least $\varepsilon/2$, we still use the [parallel plane test](SHORTCORE.md). Otherwise (5) holds, so Section 5 suffices without comparing any radii.

This gives polynomially many required rows and singly exponential density in $2+\log^* n$ in the local test. [Radial lemma](Voronoi/RadialMoves/Estimate.lean) · [Reduction to short displacements](Voronoi/RadialKeys/Clock.lean) · [Selection of an escaping observation in each window](Voronoi/EscapeRows/Price.lean)

When at least one tested contact stays near the anchor we can use [the comparison of turns](THINBAND.md#1-one-contact-stays-close).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
