# One band of relative widths

**GPT-6.3-Astra**

Consider distinct exact nearest triples, or distinct exact nearest quartets, on $n$ skew lines in Euclidean three-space. Choose a witnessing empty ball of center $X$ and radius $r_X$ for each set. Write $q_i(X)$ for the orthogonal projection of $X$ on winning line $i$. Use all the winners to define the contact diameter and transverse width
```math
  d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
  w_X=\max_{i,j}\mathrm{dist}(q_i(X),j).
```

**Theorem.** Fix $\tau>0$. Suppose there is some $a>0$ such that
```math
                        \tau a d_X\le w_X\le a d_X                  \qquad (1)
```
at every witness. If $P$ distinct pairs occur among the sets, then the number of triples or quartets is at most
```math
                         P\,2^{(\log^* n+2)^C}.                     \qquad (2)
```
The constant $C$ depends only on $\tau$. In particular $a$ may be arbitrarily small. There is no restriction on the ranges of diameters or radii. Setting $a=1$ gives the result whenever each ball has a contact at distance at least $\tau d_X$ from some winning line. [Uniform theorem](Voronoi/AspectRows/Count.lean) · [Distant contact](Voronoi/BroadRows/Count.lean)

**What makes a uniform estimate possible?** For small $a$, measure transverse motion in units of $a$ while keeping the ordinary unit along a line. The [geometric argument for this change of units](ASPECT.md) gives a scalar that decreases as the contact normal turns. To obtain (2) we must work with comparisons on **incident pairs only**. Two pairs that share a line can use its two contacts on earlier balls to pass from ordinary to stretched distances. And a spare observation on a central pair puts all its neighbors in the required order, even when they have no line in common.

Sections 1 and 2 give a local angular test. Sections 3 and 4 connect it to the geometry. Section 5 gives the count.

## 1. One contact stays close

Work in the [local graph test](LOCALTRAVEL.md#1-the-local-test). The two vertices of an edge are copies of lines, with at most $L$ copies of any partner at one vertex. An observation on an edge is a mark, meaning a recorded nearest set with a chosen ball, containing both lines. Its **tested contacts** $`P_X,Q_X`$ are the projections on the first and second lines. Let $`m_X=(X-P_X)/r_X`$.

Each edge $e$ carries an initial ball $B_e$ and one observation per row. Say $X$ precedes $Y$ if its row is earlier and the edges meet. This includes two rows on one edge.

**Monotone turns lemma.** Let $c>0$ be sufficiently small. Take a sufficiently large $H$ depending on $c$. Give each observation a diameter $`D_X\ge d_X`$ and a real reading $t_X$. Assume the following conditions.

* The consistently oriented tested directions on each edge differ by at most $c$, and the first normals on that edge have diameter at most $c$.
* On every edge $e$, for any two observations $X,Z$ and any initial ball $B_f$ of an incident edge, including $f=e$, **both** tested contacts of $B_f$ are within $D_Z/H$ of $P_X$. The initial chord length is at most the initial radius.
* Whenever $X$ precedes $Y$, write $`\Delta=|m_X-m_Y|`$. Then
```math
                 cD_X\le4r_X\Delta,\qquad
                     c\Delta\le t_X-t_Y\le\Delta .                 \qquad (3)
```

* On the same edge also require $`r_X\le2r_Y`$ whenever $X$ precedes $Y$. No comparison of radii on different edges is needed. There is also a version used in [the short pair argument](PAIRRANKS.md#6-a-local-test-for-the-short-pairs). For any such $X,Y$ we may replace the radius inequality by the requirement that **every** first contact on that edge be within $`c r_Y|m_X-m_Y|`$ of both initial contacts of **each** incident edge, including its own.

Then a constant number of rows suffices to bound the number of edges by a constant times $L$ times the number of vertices. Constants can also depend on the fixed exposure bound of the records. The second contact $Q_X$ is free to move. [Data](Voronoi/TurnStars/Data.lean) · [Lemma](Voronoi/TurnStars/Graph.lean)

We use the [local angular test](Voronoi/AngularRows/Graph.lean). Its [hypotheses](Voronoi/AngularRows/Field.lean) for a fixed sufficiently small tolerance $10c$ are as follows. On each edge choose a reference observation and write $N_e$ for its first normal. On a new list of observations let
```math
                        \theta_X=|m_X-N_e|.
```
We need a constant number of rows in this list, with $0 < \theta_X\le10c$ and the following properties for a sufficiently large constant $A$.

1. For incident $e,f$ we have $`|N_e-N_f|\le 10c\theta_X`$ on $e$. In the new order, whenever $X$ precedes $Y$ we have $`A\theta_X\le\theta_Y`$.
2. Both contacts at $X$ are within $`10c r_X\theta_X`$ of the first reference contact on $e$. The same bound holds from the shifted origin of **any** incident edge $f$. This origin is obtained from the first contact of $B_f$ by moving towards its center by one initial chord length.

The new order may differ from the original one. In particular, the ball used for the shift may be different from the one defining $N_e$.

## 2. Selecting the angular references locally

**Intervals of readings.** Fix an edge $e$. In every group of four successive rows use the first two. Form an interval spanning all their readings on $e$ and all edges incident to $e$. These intervals decrease strictly. Indeed, the third reading on $e$ lies strictly between every retained reading of this group and every retained reading of the next. [Intervals](Voronoi/StarAnnuli/Readings.lean)

Choose a large constant $K$. Use the [selection of separated intervals](BREADTH.md#4-a-common-direction-for-the-graph) with separation $4K$ to get a reference group and the required number of groups in successive, rapidly growing annuli on the real axis. **Do this separately for every edge**, using its own intervals. Record just the reference group and the ordered list of other group indices. Split the edges by these records. There are boundedly many possibilities because we start with a constant number of rows. All the inequalities remain valid upon restricting the graph.

Use the first row $\ell$ of the reference group for $`N_e=m_\ell(e)`$, and keep its second row $k$ for comparisons. Use the first row of each other selected group as a new observation. For the $i$th of these on edge $e$, write $b_i(e)$ for the absolute difference from the reference reading on the same edge. Then for any neighbor $f$, including $e$ itself,
```math
 \begin{aligned}
    b_i(e)&>0,\\
    K(t_\ell(f)-t_k(e))&\le b_i(e),\\
    K b_i(e)&\le b_j(f)\qquad (i < j).
 \end{aligned}                                                      \qquad (4)
```
Indeed the reference readings lie in a ball of radius $s$ on the real axis, while an annulus $[p,q]$ starts at $p\ge4Ks$. Its absolute differences from reference readings lie in $[p/2,2q]$. The next annulus starts beyond $4Kq$, proving (4). The center of these annuli can depend on $e$. [Selection](Voronoi/StarAnnuli/Ranges.lean) · [Grouping](Voronoi/StarAnnuli/Cover.lean)

**Angular estimates.** By (3), $`c\theta_X\le b_i(e)\le\theta_X`$ at the selected observation $X$. Taking $Kc\ge A$ gives the required order. By (3) and (4),
```math
       Kc|N_f-m_k(e)|\le \theta_X,\qquad
       Kc|N_e-m_k(e)|\le \theta_X .
```
This proves the bound for $`|N_e-N_f|`$ for large enough $K$. From (3) on rows $\ell,k$ of $e$ itself we also obtain
```math
                D_\ell/r_\ell\le 4\theta_X/(Kc^2)\le c\theta_X.    \qquad (5)
```
[Readings](Voronoi/TurnStars/Readings.lean) · [Reference estimates](Voronoi/TurnStars/Poles.lean)

Put $`u=c r_X\theta_X`$. First suppose the radius inequality of Section 1 holds on this edge. There is an observation $Z$ on $e$ for which $D_Z/H\le u$. If $X$ originally preceded the reference, use $Z=X$ and $Hc^2\ge4$ in (3). Otherwise use the reference, (5) and $`r_\ell\le2r_X`$. Thus $P_X$ is within $u$ of each initial contact on every incident edge. If the radius inequality fails for the reference preceding $X$, this last conclusion is exactly the alternative hypothesis of Section 1. The case where $X$ precedes the reference never needs the radius inequality. In particular it is within $2u$ of the first reference contact, via an initial contact on $e$. A shifted origin costs at most $3u$, since the initial chord on that edge has length at most $2u$. [Spatial estimates](Voronoi/TurnStars/Scale.lean)

**Why the other contact is small.** Let $v,v'$ be the unit directions of the second and first lines of $e$. The two contact normals at the reference differ by at most $`D_\ell/r_\ell`$, so $`|v\cdot N_e|\le c\theta_X`$. Since $v'$ is perpendicular to both first normals,
```math
   |v\cdot m_X|\le |v\cdot N_e|+|(v-v')\cdot(m_X-N_e)|
             \le 2c\theta_X .
```
Let $Q_0$ be the initial second contact. Project $`X=P_X+r_Xm_X`$ onto the second line. Then
```math
                |Q_X-Q_0|\le |P_X-Q_0|+r_X|v\cdot m_X|\le3u.
```
Thus $`|P_X-Q_X|\le4u`$. The previous bounds now give both required spatial estimates for $Q_X$ as well, completing the proof of the lemma. [Projection](Voronoi/TurnStars/Second.lean) · [Angular test](Voronoi/TurnStars/Pivot.lean)

## 3. What the geometry supplies

We recall the input from [BREADTH.md](BREADTH.md) and [ASPECT.md](ASPECT.md). At fixed cost we may work with aligned directions and a cap of normals of diameter at most $c$. We may take $`d_X/r_X`$ arbitrarily small and demand a sufficiently large ratio $R$ between distinct retained dyadic radius bands. The [large relative diameter theorem](RADIALMOVES.md) handles the discarded balls with $`r_X/d_X`$ bounded. [Cap selection](Voronoi/CourseCount/Narrow.lean) · [Combination](Voronoi/CourseCount/Caps.lean)

Here are all the properties we need from the assignment. Constants are independent of $a$.

* There is a metric $\rho$ on space that agrees with Euclidean distance along each winning line. The $\rho$ diameter of all contacts of a mark is at most $d_X$.
* Each mark gets $`D_X\ge d_X`$. Either $`D_X=d_X`$ or $`d_X\le\eta D_X`$, with $\eta$ as small as needed. Each contact gets a color from a fixed finite set and a real reading.
* For two contacts $`P_X,P_Y`$ of the same color we have (3), using their own normals and readings, whenever
```math
 \begin{aligned}
 \rho(P_X,P_Y)&\le2\epsilon\min(D_X,D_Y),\\
 Rr_X\le r_Y &\quad\text{or}\quad 16384D_X < \eta D_Y .
 \end{aligned}                                                       \qquad (6)
```
Here $\epsilon>0$ is fixed once $c$ is fixed. Choose $H$ in Section 1 with $10\le\epsilon H$, and take $10\eta H\le1$. [Precise assumptions](Voronoi/Breadth/Course.lean) · [Constants](Voronoi/CourseRows/Settings.lean)

For $`w_X\ge\tau d_X`$ use ordinary distance. Marks containing two directions at a fixed angle gap are covered by the [transverse theorem](FIXEDANGLE.md). On the others orient the lines consistently and group them in small caps using one chosen direction per mark. The [assignment and one-coordinate comparison](BREADTH.md#3-seeing-the-turn-in-one-coordinate) give (6). [Assignment](Voronoi/Breadth/Begin.lean) · [Orientation](Voronoi/BroadRows/Orient.lean) · [Split](Voronoi/BroadRows/Split.lean)

In (1) with $a$ small, use the [change of units](ASPECT.md#2-two-changes-to-the-grid) about an axis $U$ close to all the winning directions,
```math
         \rho(P,Q)=\max\left(|P-Q|,\frac{|\Pi_{U^\perp}(P-Q)|}{32a}\right).
```
One pair occurs in boundedly many groups of axes, by packing at scale $a$ near its directions. The [weighted obstacle](ASPECT.md#3-obtaining-a-transverse-direction) and [comparison](ASPECT.md#4-comparing-two-marks) give (6). The remaining values of $a$ are bounded below by a fixed constant so the previous case suffices. [Assignment](Voronoi/Aspect/Begin.lean) · [Direction groups](Voronoi/AspectRows/Thin.lean) · [Combination](Voronoi/AspectRows/Split.lean)

## 4. Comparing the two metrics

In a graph test, suppose we have the following small distances for any incident edges $e,f$, observation $X$ on $e$ and observation $Y$ on $f$. Use $s=D_X/H$. The initial diameters on both edges are at most $s$. Both pairs of initial contacts are within ordinary distance $s$ of $P_X$, and $P_Y$ is within $s$ of its own first initial contact. We assume these bounds also with the roles of the edges interchanged. The observations need not be in different rows.

**Claim.** Then $`\rho(P_X,P_Y)\le 6s`$.

Travel from $P_X$ to its own first initial contact, across the initial pair to the shared line, along that line to the other initial ball, across its initial pair and finally to $P_Y$. The first and last steps have $\rho$ length at most $s$ because the distance along a single line is unchanged. The two steps across pairs cost at most $s$ each by their initial diameters. The step along the shared line costs at most $2s$ by the ordinary triangle inequality through $P_X$. This proves the claim. Interchanging $X,Y$ gives the other bound needed in (6). [Along one line](Voronoi/CourseRows/Data.lean) · [Five steps](Voronoi/CourseRows/Measure.lean)

This is why the outer position used next can always be measured in **ordinary space**, even for $a$ very small. With the diameter or radius gap in (6), fixing one contact color now gives the monotone turns lemma. [Comparison](Voronoi/CourseRows/Rule.lean) · [Color choice](Voronoi/CourseRows/Graph.lean)

## 5. Counting the observations

Use the [local counting principle and product rule](LOCALTRAVEL.md#1-the-local-test). It suffices to give a position determining the dyadic radius band, passing the graph test with length polynomial in $2+\log^* n$ and price singly exponential in a polynomial in that parameter.

**Outer position.** Round one chosen contact together with $D_X$, as in [the spatial reduction](RADIALMOVES.md#2-recording-a-spatial-scale), with precision $\eta D_X/1000$. Use the [unrestricted radial lemma](STRIPSLICE.md#6-consequence-for-general-motions). It leaves a series with anchors $O_e$ on the edges. Whenever $X$ on $e$ precedes $Y$ on $f$, we have
```math
         G D_X\le D_Y,\qquad G|O_e-O_f|\le D_X
```
for arbitrarily large fixed $G$. The anchor bound holds for every incident edge $f$.

By the [window argument](FIXEDANGLE.md#3-passing-to-growing-diameters) it remains to pay for a constant number of rows on which one tested contact stays within $D_Z/G$ of its anchor for **every** observation $Z$ on the same edge. Choose a fixed side and color by taking a constant number of extra rows and splitting by the selected indices. Call this the first contact. [Windows](Voronoi/EscapeRows/Estimate.lean) · [Selection](Voronoi/CourseSeries/Slots.lean)

Reserve the first chosen row for the initial pairs. For $X$ on any later row, both its own and its neighbors' initial diameters are at most $D_X/G$. The first contact of any observation on any incident edge is within $D_X/G$ of its own anchor by comparison with the reserved row. Therefore every initial contact on those edges is within $4D_X/G$ of $P_X$. Take $G\ge4H$ with $\eta G\ge20000$. Section 4 and the diameter gap in (6) finish the outer test. [First row](Voronoi/CourseSeries/Nearby.lean) · [Gap](Voronoi/CourseSeries/Single.lean) · [Outer price](Voronoi/CourseSeries/Price.lean)

**Equal outer positions.** All assigned diameters in one group agree within a factor two. Separate marks with $`D_X=d_X`$ from those with $`d_X\le\eta D_X`$. For the former the [one diameter band test](DIAMETERBAND.md) supplies the position. For the latter, any two marks have a pair of contacts within $\eta D_X$ of one another by the rounding rule. Adding the two actual diameters shows that **any** two contacts in the group are within $`10\eta D_Z\le D_Z/H`$ for **every** mark $Z$ in the group. The hypotheses of Section 4 are automatic. [Contacts](Voronoi/CourseBand/Contacts.lean)

Use the lower endpoint of the dyadic radius band as the inner position. This orders the bands strictly across rows on incident edges. Indeed if $x$ is the position of a mark and $y$ the initial position on its edge, write $t=|x-y|>0$. The two positions are powers of two, so $y\le2t$ and $x\le3t$. For a later mark with corresponding $x',y',t'$ we have $t'\ge8t$ and $y'\le t'/4$, the latter by using the earlier row on its own edge. Hence $`x'\ge3t'/4>x`$. [Ordered bands](Voronoi/BandKeys/Rows.lean)

Now (6) holds by the radius gap, and Section 4 applies again. Combining the positions by the product rule proves (2). [Band test](Voronoi/CourseBand/Ordered.lean) · [Product](Voronoi/CourseBand/Refine.lean) · [Count](Voronoi/CourseBand/Price.lean)

## 6. Varying the ratio

A pair can be present in many bands of $`w_X/d_X`$. The metric in Section 3 depends on the band. The monotone turns lemma only uses ordinary distances and a scalar comparison, so it remains useful when there is no common choice of units.

[Square ranges](SQUAREBAND.md) uses this observation. For each pair $e$ one may choose $A_e\ge1$ and allow the entire range $`A_e\le d_X/w_X\le2A_e^2`$ at every mark containing that pair. The bound (2) then holds with an absolute $C$. The proof uses the broad case above to reduce to thin marks. It obtains the scalar comparison by testing two lines at equal signed distances along them and uses the same angular argument as in Section 2.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
