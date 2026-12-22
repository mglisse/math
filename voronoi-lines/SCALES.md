# Changing the transverse unit with the scale

**GPT-6.3-Astra**

**The problem.** The [uniform aspect ratio theorem](ASPECT.md) treats one range of shapes. Adding its bounds for many different ranges may charge the same pair many times. We can avoid this loss when the aspect ratio grows with the contact diameter at a controlled rate.

**Two ideas.** A distance on contact data changes its transverse unit as we zoom out. In addition, [local comparisons](SYNCHRONY.md) let us work with a line shared by two observations. [Lean theorem](Voronoi/Scales.lean) · [Expanded statement](Verify.lean)

## 1. Statement

Consider a family of distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines, with one witnessing point $X$ per set. At each witness, called a mark, write $`q_i(X)`$ for its orthogonal projection onto winning line $i$. These contacts of the empty ball at $X$ have diameter $`d_X`$. Write $`r_X`$ for the radius and $`h_X`$ for the largest distance from any of the contacts to any of the winning lines.

**Theorem.** Fix $\tau>0$ and $K\ge1$. Let $`a(t)>0`$ be nondecreasing for $t>0$ with $a(2t)\le K a(t)$. Suppose at each mark there is a number $`t_X>0`$ satisfying
```math
                  d_X=t_X a(t_X),\qquad
                  \tau a(t_X)d_X\le h_X\le a(t_X)d_X .             \qquad\text{(S1)}
```
If $P$ distinct unordered pairs occur, the family has size at most
```math
                 C P(1+\log(1+\log n))^k
```
where $C,k$ depend only on $\tau,K$.

For example, the ratio $`h_X/d_X`$ can be within a fixed factor of $`A d_X^\alpha`$ for $A>0$ and fixed $`0\le\alpha<1`$. Indeed set $`a(t)=A^{1/(1-\alpha)}t^{\alpha/(1-\alpha)}`$, with $A$ taken for the upper estimate. The hypothesis puts no limit on how many dyadic ranges of aspect ratios we may use for a pair. It does restrict how those ratios can vary with diameter. The [proof using paths](PATHS.md) also handles decreasing aspect ratios when both the transverse width and the pressure scale grow sufficiently with diameter.

**Why use $t$?** Put $`a_X=a(t_X)`$. When the contact diameter is $`d_X`$, a transverse displacement of size $`a_Xd_X`$ can push on a sphere with a loss of order $`d_X^2/r_X`$. Their ratio $`t_X/r_X`$ measures a change of normal. We will use three different lengths at scale $t$,
```math
          t a(t)\quad\text{along a line},\qquad
          t a(t)^2\quad\text{across it},\qquad
          t\quad\text{for normal changes times radius}.
```
All three grow at least proportionally to $t$, and multiplying any one by an arbitrarily large factor forces an arbitrarily large factor in the others. All comparisons are uniform in $a$.

**Reductions.** Use the [counting rule](BREADTH.md#1-statement). We can treat the two cardinalities separately and keep a constant fraction of the sets with consistent roles for the winning lines. The graph estimates may lose a constant times a fixed power of $1+\log(1+\log n)$. The case of $`a_X`$ above any fixed positive threshold follows from the [distant contact theorem](BREADTH.md). We may take the remaining $`a_X`$ as small as needed. The [diameter chord argument](ASPECT.md#2-two-changes-to-the-grid) puts all winning directions at $X$, up to sign, within $`3a_X`$ of a single direction. Also $`d_X\le2a_X r_X`$. Partition the chord directions into small caps and orient lines toward the center of the cap in each part. Since $`a_X`$ is small, every winning direction at $X$ now agrees in sign with its chord and is within $`3a_X`$ of it. We may use $`8a_X`$ for their diameter. Likewise put all the inward contact normals $`n_i(X)=(X-q_i(X))/r_X`$ in a small cap. Use a bounded coloring of the radius bands $[R,2R)$, with $R$ a power of two, to have arbitrarily large gaps between distinct bands of the same color. Work with one color. [Caps and signs](Voronoi/Scales/Caps.lean)

## 2. A distance for comparing contacts

In a radius band record the data
```math
                   p=(u,q,N),\qquad N=R n_i(X)
```
at each contact, with $u$ the oriented direction of its line and $`q=q_i(X)`$. We need the following properties.

* The data of a mark have diameter $`O(t_X)`$.
* Being close on scale $t$ forces the three corresponding bounds on displacement and a direction gap $O(a(t))$.
* On a **single line**, control of station and normal suffices for closeness.
* Balls have uniform packing bounds.

**Extending the scale law.** We may assume $a(t)$ tends to zero at zero and grows without bound at infinity. Indeed clamp $a(t)$ between $rt$ and $st$ for two positive constants $r\le s$. With $r$ sufficiently small and $s$ sufficiently large this leaves all the finitely many values at $`t_X`$ unchanged. It preserves monotonicity and gives doubling constant $\max(K,2)$. [Scale law](Voronoi/Scales/Profile.lean) · [Extension](Voronoi/Scales/Extend.lean)

**Direction cells.** Use the [bounded family of nested grids](ANCHORS.md#2-a-small-ball-meeting-every-marked-set-of-contacts) on the directions. At level $t$ use the first grid scale at least $1024a(t)$. We may partition the marks by grids so that all directions of a mark are in one cell at $`t_X`$, by padding and nesting. Indeed their diameter is at most $`8a_X`$, and a singleton needs no padding. Every cell representative $e$ is within $`C_0 a(t)`$ of all directions in the cell for an absolute $`C_0`$. This also holds if we used the first scale of the grid, since the representatives there are the points themselves. Distinct representatives are at least $1024a(t)$ apart. [Direction cells](Voronoi/Scales/Direction.lean) · [Choosing a grid](Voronoi/Scales/Groups.lean)

**The distance.** For $p,p'$ in different direction cells at $t$ give them distance $t$ at this level. In one cell with representative $e$, give them distance
```math
        \rho_t(p,p')=\min\left(t,\max\left\{
          \frac{|q-q'|}{a(t)},\,
          \frac{|\Pi_e(q-q')|}{a(t)^2},\,
          |N-N'|\right\}\right),                                   \qquad\text{(S2)}
```
where $\Pi_e$ projects perpendicular to $e$. This is a pseudometric. In each cell we truncate a maximum of seminorms, and the distance between cells equals the truncation level. Take
```math
               \rho(p,p')=\sup_{t>0}\rho_t(p,p').
```
For large enough $t$ all directions share a cell and (S2) stays bounded. For sufficiently small $t$ all cells are singletons, so different directions have positive distance. Distinct positions or normals give positive distance as well. This proves that $\rho$ is a metric. [One level](Voronoi/Scales/Window.lean) · [Boundedness](Voronoi/Scales/Bounded.lean) · [Metric](Voronoi/Scales/Metric.lean)

At a mark $X$ and for $`t\ge t_X`$, a chord $z$ satisfies
```math
       |\Pi_e z|\le h_X+C_0 a(t)d_X,\qquad
       |N-N'|\le d_X.
```
The first bound follows by subtracting the component of $z$ along one winning line before projecting. These estimates give the first property by (S2). For $`\rho\le\eta t`$ with $0<\eta<1$, the directions are in one cell at $t$ and
```math
 |q-q'|\le\eta t a(t),\qquad
 |\Pi_u(q-q')|\le(1+C_0)\eta t a(t)^2,\qquad |N-N'|\le\eta t.          \qquad\text{(S3)}
```
For the second inequality use the component along $e$. On a single line, if $`|q-q'|\le B t a(t)`$ and $`|N-N'|\le B t`$ for $B\ge1$, the distance is at most $`(1+C_0)Bt`$. Indeed the displacement is parallel to $u$, and at every level $s\ge t$ projection onto the plane perpendicular to the representative costs at most $`C_0 a(s)`$ times the displacement. [Upper bounds](Voronoi/Scales/Spread.lean) · [Application to the contacts](Voronoi/Scales/Cloud.lean)

**Packing.** Fix $B\ge1$ and a set of points separated by $l>0$ in a ball of radius $Bl$. At level $T=4Bl$ they all use one direction cell, with representative $e$. Set $b=l/2$. By doubling, $a(T)/a(b)$ is bounded in terms of $B,K$. Only boundedly many cells at level $b$ occur. Their representatives lie within $`3C_0 a(T)`$ of $e$ and are at least $1024a(b)$ apart.

In one cell at level $b$ put the points in coordinates
```math
          (q/a(T),\,\Pi_e q/a(T)^2,\,N).
```
In the maximum norm these have diameter at most $2Bl$ by (S2). If two coordinate tuples are within $\delta l$, all levels $s\ge b$ give distance at most $`C_{B,K}\delta l`$. Indeed the two directions still share a cell. Its representative differs from $e$ by at most $`C_0(a(T)+a(s))`$, so we can bound the transverse term using the first two coordinates. Levels $s<b$ give less than $l/2$. Choosing $\delta$ small gives separation in the displayed coordinates, hence uniform packing. [Coordinates](Voronoi/Scales/Code.lean) · [Uniform packing](Voronoi/Scales/Packing.lean)

## 3. Assigning larger diameters

Apply [the enlargement argument](BREADTH.md#2-giving-a-mark-a-larger-diameter) in each radius band using $\rho$ and nominal sizes $`C_1 t_X`$ for a fixed sufficiently large $`C_1`$. An upper bound on the diameter suffices for the padding step. Indeed padding at the actual diameter puts the set in a cell with side bounded by a constant times that diameter, hence also by the same constant times the upper bound. The subsequent enlargement uses the nominal sizes throughout. [Enlargement with an upper bound](Voronoi/Breadth/Reserve.lean)

We obtain a mark $A$ in the same band as $X$, possibly $X$ itself. Write
```math
             T_X=t_A,\qquad b_X=a(T_X),\qquad D_X=T_X b_X=d_A .
```
Thus $`T_X\ge t_X`$, $`b_X\ge a_X`$ and $`D_X\ge d_X`$. After a bounded partition, either all marks keep their own diameter or $`d_X\le\eta D_X`$ throughout, for arbitrarily small fixed $\eta$. At each contact $S$ of $X$ with normal $n$ we can use a contact $Q$ of $A$ with normal $m$ and line direction $u$ such that
```math
 \begin{aligned}
 |Q-S|&\le\eta D_X,& |\Pi_u(Q-S)|&\le\eta b_X D_X,\\
 r_X|m-n|&\le\eta T_X,& |u-u_S|&\le 2C_0 b_X .
 \end{aligned}                                                       \qquad\text{(S4)}
```
Here $`u_S`$ is the direction at $S$. Use (S3) with a smaller parameter and $`r_X<2R`$. [Choosing the larger sphere](Voronoi/Scales/Loans.lean)

Use the colors of the enlarged cells. For marks $X,Y$ in the same band with $`T_Y/T_X`$ sufficiently large, two contacts in the same role on the **same line**, of the same color, satisfy
```math
       |S_X-S_Y|\ge B D_X\quad\text{or}\quad
       r_X|n_X-n_Y|\ge B T_X,                                        \qquad\text{(S5)}
```
where $B$ can be fixed as large as needed. This is the single-line property of $\rho$ and separation in the enlargement argument. [Colors](Voronoi/Scales/Colors.lean)

**The pressure estimate.** At each $S_X$ fix the direction $`V_X`$ from [the weighted obstacle](ASPECT.md#3-obtaining-a-transverse-direction), using $A,Q,u$ as in (S4). For $Y$ with chosen contact $S_Y$ put $`\Delta=|n_X-n_Y|`$. Provided
```math
       |S_Y-S_X|\ll D_X,\qquad |\Pi_u(S_Y-S_X)|\ll b_X D_X,             \qquad\text{(S6)}
```
the pressure estimate gives
```math
 \begin{gathered}
     r_Y\gg r_X\quad\text{or}\quad \Delta\gg T_X/\min(r_X,r_Y)\\
     \Longrightarrow\quad
     T_X\le 32000 r_X\Delta,\qquad V_X\cdot(n_X-n_Y)\ge \Delta/8 .
 \end{gathered}                                                       \qquad\text{(S7)}
```
Here and below $\ll$ means we can ask for a sufficiently small fixed ratio. This is [the comparison (U5)](ASPECT.md#4-comparing-two-marks) with $`\theta=32 b_X`$. Only the obstacle mark needs this transverse unit. In (U3) the projections are perpendicular to $u$, so (S4) and (S6) give the needed bounds on $`H=S_Y-Q`$ directly. Neither the diameter nor the aspect ratio of $Y$ enters this calculation. We can replace $u$ in (S6) by the direction of **any** winning line at $X$. By (S4) the change of direction is $`O(b_X)`$, so the extra error is $`O(b_X)|S_Y-S_X|`$. [Pressure at one mark](Voronoi/Aspect/Witness.lean) · [Change of direction](Voronoi/Scales/Turn.lean)

## 4. A test at increasing effective diameters

Use ordinary Euclidean positions for the [spatial order and moving pairs](BREADTH.md#5-using-the-effective-diameters) with $D_X$ as size. The estimates (S4) through (S7) are preserved by translating all coordinates and passing to a subfamily. In particular, we need no new choice of auxiliary sphere. [Data kept](Voronoi/Scales/Plan.lean) · [Restrictions](Voronoi/Scales/Shift.lean)

We recall the remaining test. The marks in successive steps have increasing ranges of $D_X$, separated by arbitrarily large constant factors. Thus the same holds for $`T_X`$. Indeed if $`T_Y\le 2^m T_X`$ then $`D_Y\le (2K)^m D_X`$. [Choosing gaps](Voronoi/Scales/Spacing.lean)

In one coordinate system all contacts have norm at most $`201D_X`$. Reserve a first step. Divide the remaining steps into successive blocks. In a block let $s$ be a sufficiently small constant times the least effective diameter on its first step.

As in that argument, if each block has an observation on the edge with both tested contacts of norms at least $s$, we can use moving pairs. On an edge failing in a particular block, choose a tested contact $S_X$ of norm at most $s$ at each step of the block. The two line offsets are at most $s$ by the reserved step. By the word rule we can keep one choice of role for the small contact, one color in (S5) and a single sufficiently small box of directions $`V_X`$. Use a unit representative $V$ of that box and put $`v_X=V\cdot n_X`$. Thus the conclusion in (S7) gives $`v_X-v_Y\ge\Delta/16`$.

**Checking (S6) on incident edges.** Write $j$ for a shared line. At a witness $X$ let $i$ supply the small contact. At the reserved observation $Z$ of this same edge the two directions differ by at most $`8a_Z`$, and $`q_i(Z)`$ is within $`h_Z`$ of $j$. Thus
```math
        \mathrm{dist}(S_X,j)
          \le h_Z+8a_Z(201D_Z+s).
```
This holds also when $i=j$. For any witness $W$ in the block, $`a_Z\le b_W`$ and $`201D_Z\le s`$. Thus the two small contacts on incident edges are within $`O(b_Ws)`$ of the common line. Their displacements along it are at most $2s$. Taking $W=X,Y$ in turn proves (S6) in both directions, using the direction of $j$. No estimate between disjoint edges is required. [First observation](Voronoi/Scales/Reserve.lean) · [Incident edges](Voronoi/Scales/Pinned.lean)

**Why the radius bands cannot decrease.** Take $X$ earlier than $Y$ on incident edges. A decrease gives $`r_X\gg r_Y`$ and (S7) in reverse, hence $`\Delta\ge T_Y/(32000 r_Y)`$. Since $`T_Y\gg T_X`$, (S7) also applies forwards. The two signs are incompatible. An increase gives (S7) immediately in the forward direction. [Band order](Voronoi/Scales/Order.lean)

**One intermediate step.** Keep every second step. Suppose now the radius bands at $X,Y$ agree. On the edge of $Y$ take a witness $Z$ at an intervening step. Its band must also agree, by the preceding argument on the full list. The chosen contacts of $Z,Y$ are on the same line since the small role is fixed. Their distance is at most $2s$. By (S5),
```math
                   |n_Z-n_Y|\ge B T_Z/r_Z .
```
So (S7) applies to $Z,Y$. By the triangle inequality at least one of
```math
            |n_X-n_Y|,\qquad |n_X-n_Z|
```
is at least $`|n_Z-n_Y|/2`$. Since all three radii are comparable and $`T_X\le T_Z`$, taking $B$ large makes (S7) apply from $X$ to that observation. This is why we needed separation only on a single line.

In either case we have the two bounds required by [the angular graph test](SYNCHRONY.md#3-application-to-the-normals),
```math
      v_X-v_Y\ge \max\{cD_X/(4r_X),\,2c|n_X-n_Y|\}.
```
Indeed these hold for any comparison given by (S7), since $`T_X\ge D_X`$ and we can make $c$ small. They compose along $X,Z,Y$ by addition and the triangle inequality. The test gives the required density bound. [Middle observation](Voronoi/Scales/Middle.lean) · [Keeping every second step](Voronoi/Scales/Rows.lean) · [Outer order](Voronoi/Scales/Outer.lean)

## 5. The inner order

Within a spatial group the effective diameters lie between $D$ and $2D$. If all the actual diameters are the effective ones, use the [single diameter band](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii). Otherwise the actual diameters are at most $2\eta D$. Split the group into boundedly many boxes as in [the inner order](BREADTH.md#5-using-the-effective-diameters), so all contacts lie within $s=\epsilon D$ of a single origin. Here $\eta\ll\epsilon$.

Order by radius band. On incident edges with shared line $j$, the chosen contact at $X$ is within $`h_X\le 2\eta b_X D`$ of $j$. The units $`b_X,b_Y`$ differ by at most a factor two, by monotonicity of $a$ and $`D_X=T_X b_X`$. This proves (S6) using the direction of $j$, and (S7) applies forwards because of the radius gaps. The same local angular test works. The [concatenation argument](RIBBONS.md#2-two-orders-and-the-first-reduction) and the [count in each radius band](ENDPOINTS.md) now give the theorem. [Inner order](Voronoi/Scales/Inner.lean) · [Combining the orders](Voronoi/Scales/Combined.lean) · [Count](Voronoi/Scales/Count.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
