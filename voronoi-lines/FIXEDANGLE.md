# A transverse pair at every ball

**GPT-6.3-Astra**

Let $M$ be a family of distinct exact nearest triples, or a family of distinct exact nearest quartets, on $n$ skew lines in Euclidean three-space. An exact nearest set consists of **all** lines attaining the minimum distance at some center. Write $P$ for the number of distinct pairs contained in at least one member of $M$.

**Theorem.** Fix $\tau>0$. Suppose each member contains two lines whose unit directions $u,v$ satisfy $|u\cdot v|\le 1-\tau$. Then
```math
                  |M|\le P\,2^{(\log^* n+2)^C} .                   \qquad (1)
```
Here $C$ depends only on $\tau$. The iterated logarithm counts binary logarithms down to one or less. [Exact theorem](Voronoi/TransverseRows/Count.lean) · [Bounded exposure version](Voronoi/TransverseRows/All.lean)

The transverse pair may change from ball to ball. The bound controls the average number of appearances per pair. Pairs of nearly parallel lines and pairs with arbitrarily close contacts enter the count on the same footing. The radii and contact diameters can range over arbitrarily many scales.

## 1. Why use two different balls as references?

Let $X$ denote the center of a witnessing empty ball of radius $r_X$. Write $q_i(X)$ for the orthogonal projection on a winning line $i$, $`n_i(X)=(X-q_i(X))/r_X`$ for its inward normal and $d_X$ for the diameter of all the contacts. Our difficult case is a sequence of balls with rapidly increasing $d_X$ and a contact of one tested line staying near a point $O$. After selecting a subsequence and assigning scales as described below, two measurements behave very differently.

* **Space.** The earliest ball has the smallest diameter. Its contacts give good origins, even after a shift by the length of the chord between the two tested contacts.
* **Angle.** Changing to a later ball turns the normal by a distance comparable with $`d_X/r_X`$ at the earlier ball. These angular scales decrease rapidly after keeping every $k$th observation for a suitable constant $k$. The last ball gives the most accurate pole.

Using the earliest ball for the origin and the last for the pole lets us resolve the contact positions and the angular changes at the same time. It also lets a group of up to six pairs choose a common frame after the pairs have been specified.

We prove the change of normal first. Sections 3 and 4 explain how to obtain the sequence from the counting problem. Sections 5 to 7 use the two references.

## 2. Comparing normals at nearby contacts

Discard all marks with $`r_X\le H d_X`$ by [the large relative diameter theorem](RADIALMOVES.md), for an arbitrarily large fixed $H$. Here a mark is a nearest set with a chosen witness. Use a constant partition so the normals have diameter at most one, or any smaller prescribed constant. It suffices to group one normal per mark since the others differ from it by at most $1/H$. Also separate dyadic radius bands by congruence classes of their indices so that different retained bands have radius ratio at least $10^8$. [Preparation](Voronoi/TransverseRows/Caps.lean)

For contacts $A,B$ at $X,Y$, with normals $m,n$, write $r=r_X$, $R=r_Y$ and $\Delta=|m-n|$. The transverse pair at $X$ gives
```math
              \min(r,R)\Delta\le C_0(d_X+|A-B|)                     \qquad (2)
```
with $C_0\ge1$ depending only on $\tau$. Indeed a larger turn would make both transverse directions nearly perpendicular to both $m+n$ and $m-n$. [Proof of (2)](RADIALMOVES.md#6-extension-of-the-radial-lemma-to-transverse-lines) · [Lean](Voronoi/TransverseCap/Normal.lean)

**Assigned diameter.** Choose $0\lt \eta\le10^{-18}/C_0$. Apply [the assignment of BREADTH.md, Section 2](BREADTH.md#2-giving-a-mark-a-larger-diameter) inside the radius bands. For precise constants see [the assignment lemma](Voronoi/Breadth/Loans.lean). Each contact carries its mark and line, so we can color the contacts separately. The auxiliary balls in the second property remain available after further selections.

1. Each mark has a number $`D_X\ge d_X`$. Either $`D_X=d_X`$ or $`d_X\le\eta D_X`$.
2. There is a ball of radius $\rho$ in the same band, with contact diameter $D_X$. Each contact $A$ of $X$ has a corresponding contact $A'$ on this ball, with normal $m'$ satisfying
```math
               |A-A'|\le\eta D_X,\qquad r|m-m'|\le\eta D_X.
```
3. There is a bounded coloring of the contacts. Within a band, if $A,B$ have the same color and $`16384 D_X\lt \eta D_Y`$, then
```math
                  \max(|A-B|,r\Delta)\ge 10 C_0 D_X .
```

**A lower estimate independent of directions.** If $R\ge10^8r$ and $|A-B|\le10^{-15}D_X$, then
```math
                         D_X\le4000r\Delta.                         \qquad (3)
```
Take a contact $T$ of the auxiliary ball at distance at least $D_X/2$ from $A'$. For any point $Q$ outside its interior we have $2\rho m'\cdot(Q-A')\le |Q-A'|^2$, by expanding the square of the distance to the center. Equality holds for $T$. The point $B$ lies outside its interior, while $T$ lies outside the interior of the ball of $Y$. Subtracting gives
```math
 (m'-n)\cdot(T-B)\ge
       \frac{|T-A'|^2-|B-A'|^2}{2\rho}-\frac{|T-B|^2}{2R}.
```
The right side exceeds $D_X^2/(20r)$ since $\rho\le 2r$, $|B-A'|\le2\cdot 10^{-15}D_X$ and $|T-B|\le2D_X$. Subtract the error $|m-m'|$ to get (3). [Pressure inequality](Voronoi/Breadth/Pressure.lean) · [Use here](Voronoi/TransverseCap/Lower.lean)

**Two consequences.** Now take $|A-B|\le\eta D_X$. If $Y$ is in a higher band, (2) and (3) force $`D_X=d_X`$, since $`d_X\le\eta D_X`$ would give $`r\Delta\le 2C_0\eta D_X`$. Thus **at an enlarged diameter there is no such nearby contact in a higher band**. [Lean](Voronoi/EqualBoxes/Loans.lean)

Suppose in addition the two colors agree and $`16384D_X\lt \eta D_Y`$. In the same band (2) gives $`r\Delta\le4C_0D_X`$, contradicting property 3. If $Y$ is in a lower band, use (3) at $Y$ and (2) at $X$ to get $`D_Y\le8000C_0D_X`$, again impossible. Thus $Y$ is in a higher band, and for $K=\max(4000,2C_0)$,
```math
             D_X=d_X,\qquad
             \frac{d_X}{K r}\le\Delta\le K\frac{d_X}{r}.             \qquad (4)
```
This holds even on changing both labels. [Separation](Voronoi/TransverseCap/Separated.lean) · [Form used below](Voronoi/PinnedScale/Change.lean)

## 3. Passing to growing diameters

We recall the [local counting principle and product rule](LOCALTRAVEL.md#1-the-local-test). Color the input to retain a constant fraction as [recorded marks](Voronoi/Short/Marks.lean). Give each mark a position in a fixed dimensional normed space, determining its radius band. Test this position on a bipartite graph on copies of the lines, with at most a fixed number $L$ of edges to any one partner label at each vertex. Write $X\prec Y$ if the observations are on incident edges $e,f$ and the row of $X$ is earlier. Allow $e=f$.

On each edge choose a core mark $B_e$ and one observation per row, all recording the two labels of the edge. For a position $p$ write $`R_X=|p(X)-p(B_e)|`$. Assume $R_X>0$ and, for an arbitrarily large fixed gap,
```math
      |p(B_e)-p(B_f)|\ll R_X,\qquad R_X\ll R_Y\quad(X\prec Y).
```
The first condition holds for every $f$ incident to $e$. With $s=2+\log^* n$, a polynomial number of rows must imply at most $2^{s^{O(1)}}$ edges per vertex on average. The test allows the size restriction of [RADIALMOVES.md, Section 1](RADIALMOVES.md#1-a-graph-test). We use its selection rule repeatedly. With a fixed number of colors we can select a common list of rows of one color by grouping edges according to their color and selected indices. This costs a single exponential at polynomial length, and a constant at constant length.

**Outer position.** Round $(q(X),D_X)$ for one contact per mark as in [RADIALMOVES.md, Section 2](RADIALMOVES.md#2-recording-a-spatial-scale), using error at most $\eta D_X/1000$. Equal positions give assigned diameters $D_X$ within factor two, and the two chosen contacts are at distance at most $\eta D_X$. For different positions,
```math
                D_X\le (4000/\eta)|p(X)-p(Y)|.
```
[Precision](Voronoi/RadialKeys/Keys.lean)

**Inside one position.** Refine by the bit $`D_X=d_X`$. On the enlarged side all marks are in one radius band by Section 2. On the other side the true diameters are within factor two. Use the inner normal position of [DIAMETERBAND.md](DIAMETERBAND.md), choosing units separately here but determining the band in the original units. The lower bound on $H$, the cap of normals and the band separation above meet that test's requirements. The bit costs two rows since a binary coordinate cannot have two positive distances from the same start with a large ratio. The product rule adds the inner and outer lengths and density bounds. [Bit](Voronoi/LocalBits/Pieces.lean) · [Rescaling](Voronoi/EqualBoxes/Band.lean) · [Combination](Voronoi/EqualBoxes/Price.lean)

**Different positions.** Write $O_e$ for the spatial part of $p(B_e)$. The proof of [RADIALMOVES.md, Section 2](RADIALMOVES.md#2-recording-a-spatial-scale) applies with $D_X$ in place of $d_X$ since $`d_X\le D_X`$. At large displacement, $`R_X\ge100D_X`$, both contacts move out and the transverse radial lemma applies. For the other color we may require, for any fixed $F$,
```math
  |q_i(X)-O_e|\le201D_X,\qquad F|O_e-O_f|\le D_X,\qquad
                     F D_X\le D_Y\quad(X\prec Y).                   \qquad (5)
```
The first inequality holds for every recorded contact, the second for any neighboring edge. [Series](Voronoi/RadialKeys/Series.lean) · [Reduction](Voronoi/RadialKeys/Clock.lean)

## 4. A window with a contact near the anchor

Take $G$ sufficiently large. Choose $F\ge G$ with $\varepsilon F\ge4000 G$, where $\varepsilon$ is the constant in [the transverse radial lemma](RADIALMOVES.md#6-extension-of-the-radial-lemma-to-transverse-lines). Divide the rows into consecutive windows of some fixed length. On each edge and in each window let $D_*$ be the smallest assigned diameter there.

If some window on the edge has **at least one tested contact** within $D_*/G$ of $O_e$ at every observation, group the edge by such a window. We will give a constant density bound in each group.

For all remaining edges take one observation from each window where both tested contacts are farther than $D_*/G$. The index can be chosen independently for each edge. Indeed, let $X$ be chosen in an earlier window on an incident edge and $Y$ in a later one on $f$. By (5), for either tested contact $A$ of $X$ and either $B$ of $Y$,
```math
   |A-O_f|+d_X\le203D_X\le (203/F)D_*
                    \le(\varepsilon/16)|B-O_f|.
```
Here $D_*$ refers to the later window on $f$. Thus the radial lemma pays for these edges with polynomially many windows. [Selection](Voronoi/EscapeRows/Free.lean) · [Step](Voronoi/EscapeRows/Step.lean) · [Total cost](Voronoi/EscapeRows/Estimate.lean)

In a group with one fixed window, select a common side and a common contact color from Section 2 across a constant number of rows. Call the chosen side left, and write $`A_X,m_X`$ for its contact and normal. For $X\prec Y$ after omitting the first row, the first diameter on the edge of $Y$ is at most $D_X$, by (5). Hence
```math
                     |A_X-A_Y|\le 3D_X/G .
```
Take $\eta G\ge20000$. Now (4) applies. Drop the last row to ensure $`D_X=d_X`$ everywhere, using that last row in (4) on the same pair. Put $`\alpha_X=d_X/r_X`$. We have reduced to
```math
 \begin{aligned}
    G|A_X-O_e|&\le d_Z &&\text{for every observation }Z\text{ on }e,\\
    \alpha_X/K\le |m_X-m_Y|&\le K\alpha_X &&(X\prec Y).
 \end{aligned}                                                      \qquad (6)
```
[Common side](Voronoi/AnchorRows/Color.lean) · [Nearby contacts](Voronoi/PinnedScale/Near.lean) · [Actual diameters](Voronoi/PinnedScale/Diameter.lean)

## 5. Turning the scale order around

**Packing lemma.** Let $U\prec V$ be observations on incident edges. With a fixed number of rows between them and one row after $V$, we have $`G\alpha_V\le\alpha_U`$.

Indeed, the normals on the edge of $U$ from its row up to the one before $V$ lie in a ball of radius $K\alpha_U$ about $m_U$. With enough rows there are two, say at $X\prec Y$, within $\alpha_U/(2K^3G)$ of each other. By (6), $`\alpha_X\le\alpha_U/(2K^2G)`$. Take $Z$ after $V$ on its own edge. Apply (6) from $X$ to both $V$ and $Z$, then from $V$ to $Z$,
```math
           \alpha_V\le K|m_V-m_Z|\le 2K^2\alpha_X .
```
This proves the lemma with no monotonicity assumed. [Packing](Voronoi/TurnDecay/Ball.lean) · [One spare row](Voronoi/TurnDecay/Ratio.lean) · [Thinning](Voronoi/TurnDecay/Pass.lean)

Retain a subsequence with the required spacing and write $N_e$ for the left normal in the final retained row on $e$. On earlier rows let $`v_X=m_X-N_e`$ and $`\theta_X=|v_X|`$. We now have
```math
        Gd_X\le d_Y,\quad G\alpha_Y\le\alpha_X\quad (X\prec Y),
        \qquad \alpha_X/K\le\theta_X\le K\alpha_X.                 \qquad (7)
```
For two incident edges $e,f$ and any observation $Z$ on $e$ before the final row, (6) gives $`|N_e-N_f|\le2K\alpha_Z`$ by comparison with $m_Z$. In particular, if a row is left between $X$ on $e$ and the final one,
```math
                         |N_e-N_f|\le(2K/G)\alpha_X.               \qquad (8)
```
[Angular scales](Voronoi/PinnedRows/Height.lean) · [Change of pole](Voronoi/PinnedRows/Angles.lean)

Select one of two cases according to whether the **right** contact is within $\mu d_X$ of $O_e$, for sufficiently small fixed $\mu$. The left contact already satisfies (6). From now on both row counts and density bounds are constant.

## 6. Both tested contacts close

We use a local form of [the angular test](DIAMETERBAND.md#2-a-short-chord-in-a-small-box). Choose a sufficiently small $c>0$. Each edge specifies a reference mark with left normal $N_e$ and left contact $P_e$. It also specifies a mark of chord at most its radius. Move the left contact of this latter mark one chord length toward its center to obtain $Z_e$.

**Two-reference angular test.** Suppose $0\lt \theta_X\le c$ and the turns grow by a sufficiently large factor, depending on $c$, in the order used for the test. For $X$ on $e$ and each neighboring edge $f$ require
```math
    |N_e-N_f|\le c\theta_X,\qquad
    |Q-P_e|,\ |Q-Z_f|\le c r_X\theta_X                            \qquad (9)
```
for both tested contacts $Q$ at $X$. Then a constant number of rows bounds the density.

Here is why the references can be different. The angular argument uses the middle edge $f$ of a three-edge path to supply a pole $N_f$ and an inward origin $Z_f$. On any of the three edges the two readings, at $O=P_e$ and $O=Z_f$, use
```math
                  \frac{X-O}{r_X}=N_f+v_X+(N_e-N_f)+\frac{A_X-O}{r_X}.
```
Each error is at most $c\theta_X$. The relative direction and slope estimates of [LOCALTRAVEL.md, Section 4](LOCALTRAVEL.md#4-two-ways-to-pay-for-a-change-of-position) apply at both origins. The [inward shift](INWARD.md) uses the chord condition only at the mark giving $Z_f$. One intervening row transfers the scale order between the two outer edges of the path. This gives the same three-edge obstruction. [Exact hypotheses](Voronoi/AngularRows/Field.lean) · [Readings](Voronoi/BoxAngles/Sight.lean) · [Path](Voronoi/AngularRows/Test.lean) · [Test](Voronoi/AngularRows/Graph.lean)

Use the final observation as reference and the first for the inward origin. At that first observation $U$ on $f$ the chord is at most $`d_U\le r_U`$, so $`|Z_f-O_f|\le 2d_U`$. For $X$ later on $e$, (5) and (7) give $`|Z_f-O_e|\le3d_X/G`$. Also $`|P_e-O_e|\le d_X/G`$ by (6). Thus the contact inequalities in (9) follow from $3/G\le\mu$ and $2\mu K\le c$. The poles satisfy (9) by (8) if $2K^2\le cG$. The turns are at most $K/H$.

Omit the first row and the last two, then **reverse the remaining rows**. By (7) the turns grow by at least $G/K^2$ on incident edges. We can make this factor sufficiently large. [Origins](Voronoi/PinnedRows/Scale.lean) · [Resolution](Voronoi/PinnedRows/Distance.lean) · [Reversal](Voronoi/SmallTurns/Backwards.lean) · [Density](Voronoi/SmallTurns/Graph.lean)

## 7. Only the left contact close

Keep the increasing diameter order. A common origin and pole for the entire graph could cost much more accuracy than we have. A local choice suffices.

**Mixed test.** We use the [mixed projection](EXPONENT.md#10-the-mixed-projection) on at most six edges at a time, connected by walks of length at most four between edges. It suffices to find in each such group an origin $O$, unit pole $N$ and a fixed number of rows as follows. In these coordinates write
```math
                  X-O=z_XN+W_X,\qquad W_X\perp N.
```
Fix $K\ge100$ and $0\lt \mu\le1/4$. The test supplies small $\delta,\xi>0$, a large gap $B$ and the number of rows.

* Every recorded contact at $X$ is at distance at most $(2K+403)d_X$ from $O$. Its line direction $u$ satisfies $`|u\cdot N|\le(2K+403)d_X/z_X`$. We have $z_X>0$ and $`|z_X-r_X|,|W_X|\le(2K+403)d_X`$.
* The left tested contact is within $\delta d_X$ of $O$, the right at least $\mu d_X/2$ away.
* On each side the tested directions have diameter at most $\xi/2$. The unit vectors along $W_X$ are within $\xi/2$ of one vector. Each $`|W_X|\ge d_X/(2K)`$, and each later $|W_Y|$ exceeds $B|W_X|$ for **any** two edges in the group.

Under these conditions the mixed projection gives an order with one consecutive block per label on each side. Its common parabola needs to work only for these edges. Indeed one restricts to the selected marks, where a recorded label of either tested role must be that row's designated label of this role. The small and large contact bounds therefore hold on all of its recorded appearances. Apply the [six-edge counting argument](DIAMETERBAND.md#3-what-we-need-from-high-centers). This gives constant density. [Mixed projection with exposure](Voronoi/MixedBlocks/Uniform.lean) · [Local hypotheses](Voronoi/MixedLists/Look.lean) · [Restriction](Voronoi/MixedLists/Series.lean) · [Counting](Voronoi/MixedLists/Sparse.lean)

**Making the choices in the right order.** Reserve four or more rows at each end and leave at least four intervening rows between observations. Before the group is known, select common codes to cluster the two line directions and put all $`v_X/\theta_X`$ within $\xi/4$ of one vector. In a group pick an edge $f$ and take $O=O_f$, $N=N_f$.

For $X$ on any edge $e$ in the group, the spare rows and a walk to $f$ give
```math
 \begin{aligned}
    G|O_e-O|&\le4d_X,&
    G|N_e-N|&\le 8K\alpha_X,\\
    G|A_X-O|&\le5d_X,&
    Gd_X&\le d_Y\quad\text{for every later selected }Y .
 \end{aligned}                                                      \qquad (10)
```
Indeed for the origins use earlier rows on successive neighbors so that each diameter is at most $d_X$. For the poles use later rows so that each angular scale is at most $\alpha_X/G$, and compare the two final normals through the intermediate normal as in (8). Each change of edge costs one row. [Scales](Voronoi/PinnedRows/Walk.lean) · [Origins](Voronoi/PinnedRows/Origins.lean) · [Poles](Voronoi/PinnedRows/Poles.lean)

**Horizontal error.** From (7) and (10), $`|m_X-N|\le2K\alpha_X`$. Use $`X-O=A_X-O+r_Xm_X`$ and $`1-N\cdot m_X=|m_X-N|^2/2`$. This gives
```math
 \begin{aligned}
 |W_X-r_Xv_X|
  &\le |A_X-O|+r_X|N_e-N|+r_X |m_X-N|^2/2\\
  &\le (5+8K+2K^2)d_X/G ,
 \end{aligned}                                                      \qquad (11)
```
taking $H\ge G$. We have $`d_X/K\le r_X\theta_X\le Kd_X`$. Thus for sufficiently large $G$,
```math
       d_X/(2K)\le |W_X|\le 2Kd_X,\qquad
       \left|\frac{W_X}{|W_X|}-\frac{v_X}{\theta_X}\right|\le \xi/4 .
```
So our direction code works for the pole just chosen. The growth condition follows for $G>4K^2B$. The required left and right distances follow from (10) and the definition of this case. [Projection](Voronoi/TipView/Horizontal.lean) · [Error](Voronoi/TipView/Error.lean) · [Direction](Voronoi/TipView/Direction.lean) · [Growth](Voronoi/TipView/Center.lean)

Finally all recorded contacts lie within $2d_X$ of $O$, and $`|X-O-r_XN|\le(2K+1)d_X`$. Hence the height bounds hold. For a winning direction $u$ use $u\cdot(X-q_i(X))=0$ to get $`z_X|u\cdot N|\le |W_X|+|q_i(X)-O|`$. This verifies the remaining hypotheses. [Localization](Voronoi/TipView/Bound.lean) · [Mixed test](Voronoi/TipRows/Graph.lean) · [Both cases](Voronoi/TipRows/Both.lean)

**Dependence of constants.** Fix the transverse angle, the cap and the assignment. Choose $c$ from the angular test, then $\mu$, then $\delta,\xi,B$ from the mixed test. Now choose $G$ and $H$ large enough for both tests and the inside of a spatial position. Choose the lengths backwards through the selections and the packing lemma. They are constant through Section 4's test of a single window. The radial lemma uses polynomially many windows. Finally choose $F$ and the gap in the outer position. The local counting principle proves (1). [Prepared sample](Voronoi/TransverseRows/Fixed.lean) · [Removing restrictions](Voronoi/TransverseRows/Narrow.lean) · [Per pair](Voronoi/TransverseRows/Count.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
