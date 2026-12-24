# Counting by the direction of turn

**GPT-6.3-Astra**

**Result.** For $n$ arbitrary lines in Euclidean three-space the total number of connected Voronoi features, memberships of minimizing lines and ordered closure incidences is $`O_j(n^2 L_j(n))`$ for every fixed positive integer $j$. Here $L_0(n)=\max(2,n)$ and $`L_{j+1}(n)=1+\log_2 L_j(n)`$.

**Idea.** When two lines touch the same empty sphere close together, each contact normal reads a small number on the other line's direction. Order the observations so that a turn on the normal circle **increases** the magnitude of this reading. Now a restriction on the contact position propagates through all later observations connected to the first one. This lets us find a common spatial origin after reducing a graph to a few lines. Choosing origins in advance from the spatial tree alone can cost almost a double logarithm.

## 1. The estimate on triples

Use distinct sets of exactly three nearest lines among $n$ skew lines. Choose for each set a witnessing center $X$, called a mark. Write $P$ for the number of different pairs used. We prove
```math
                  \#\{\text{marks}\}=O_j(P L_j(n)).                \qquad (1)
```
This holds also for [tested triples](QUARTETS.md#3-keeping-the-original-ties), which allow other lines to touch the same sphere.

See the [Lean proof for triples](Voronoi/Latch/Finish.lean), its [per-pair version](Voronoi/AllIterates/Pairs.lean) and the [whole diagram theorem](Voronoi/AllIterates.lean). The [lower bound](CUBICS.md) on the complexity is $\Omega(n^2\alpha(n))$, with $\alpha$ the inverse Ackermann function. The present result still leaves a gap.

### Three ranges

Write $q_i(X)$ for the orthogonal projection of $X$ on one of its three lines. It is the contact of that line with the empty sphere of radius $r_X$. Write $`m_i(X)=(X-q_i(X))/r_X`$ for the unit normal towards the center. Use the three contacts to define
```math
      d=\max_{i,k}|q_i(X)-q_k(X)|,\qquad
      h=\max_{i,k}\mathrm{dist}(q_i(X),k),\qquad
                Q=d/h,\qquad t=dQ,\qquad \theta=t/r_X .
```
We call $t$ the pressure. It is the scale of a turn, measured in units of length on the sphere, that can change the reading of a diameter chord by order $d^2/r_X$. Indeed its component perpendicular to either line has length at most $h$.

Give the ends of a shortest contact chord of length $\ell$ the roles $x,y$ and the remaining line role $z$. Orient the two short lines in agreement and set
```math
           \sigma=|u_y-u_x|,\qquad H=\ell/\sigma
```
for their unit directions, taking $H=+\infty$ for parallel lines. Use a sufficiently large fixed $\Lambda$ as in the second case below.

* For $H\le dQ^{0.95}$ use [the scalar order for small readings](ACCURACY.md#2-a-scalar-order-for-small-readings-too). The short pair itself locates the normal to the accuracy needed there.
* For $H\ge\Lambda t$ use [the order by accuracy](ACCURACY.md#3-ordering-by-accuracy-for-large-readings). The turns used for a long pair are too small to change the reading on a short partner appreciably.
* We treat the remaining case
```math
                         dQ^{0.95} < H < \Lambda t .                    \qquad (2)
```
  Here a turn towards the common direction of the angular test might nearly cancel the reading. The long pair can have a different short partner at each observation. We must choose the direction of comparison with care.

### Structure of the proof for (2)

1. [Two counting rules](JOINT.md#1-two-counting-rules) let us count marks by checking sparse graphs of repeated pairs. At a shared line there is extra information in the test. The pairs are connected through observations in a common **suffix** of the time order.
2. On each short pair we first pay for a list of approximate readings. The graph test for the short pairs is needed only at this stage. The readings grow rapidly along a repeated pair. [SHORTROWS.md](SHORTROWS.md) uses this to prove the short graph bound. It also treats the other order in which the reading stays nearly constant.
3. The second count needs only the long pairs. The price of using an approximate reading is that a short pair can have many times for one list entry. We prove in Section 5 that the whole interval to its last use is safe for recognizing a radius band. The two long pairs can make the same choice between recording that band and supplying directions for lookup.
4. Both counts need a graph test on long pairs. The propagation argument in Section 4 works even when the path giving the connection leaves the angular range of the test. Sections 6–7 turn it into the required graph bound.

We finish with the transfer to arbitrary lines. The two arguments for the other ranges of $H$ and this argument use the same [geometric reductions](DOUBLE.md#2-lists-paths-and-three-geometric-tests). We do not use the [grouping by spatial origins](RADIX.md#1-the-grouping-problem).

## 2. Information before ordering the normals

Fix $j$. A small factor means at most a constant times a fixed power of $L_j(n)$. To **pay** for a family means to bound its size by $P$ times a small factor. At the end increase $j$ by one to absorb the powers.

Use [Sections 2–7 of DOUBLE.md](DOUBLE.md#2-lists-paths-and-three-geometric-tests) with the [accounting of RANGES.md](RANGES.md#1-counting-conventions), including the greedy reduction to families without a covering relation. These reductions can be applied within (2). We recall their consequences, after paying for some marks directly.

* Roles are fixed on disjoint sets of labels. We can make $Q$ as large as needed. Oriented directions and inward normals lie in arbitrarily small caps, one for each kind of vector. Use dyadic radius bands with ratios above $10^{16}$ between retained bands.
* Each long pair $xz,yz$ has length at least $d/2$ and transverse width at least $h/18$. Width means the larger of the two distances from one contact to the other line. All direction gaps are at most $8/Q$, and $t\le 2r_X$.
* For the short pair write
```math
      G=\max(\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)),\qquad
                   B_X=\ell+G/\sigma .
```
  We can take
```math
       \ell/d,\sigma\le Q^{-100},\qquad B_X\le c d ,                \qquad (3)
```
  with $c$ any sufficiently small fixed constant. Indeed for (2) we have $\ell/Q\le\Lambda\sigma d$. Apply the [sufficient width estimate](OPPOSITE.md#1-statement) with constant as large as needed relative to $\Lambda/c$. Also $G/\ell\le c Q^{-0.95}$.
* There is a spatial tree on the positions $q_x$. Its cells have diameter at most four times their scale. At each mark let $C$ be its coarse cell of scale $W$, with
```math
               dQ^{2^{-34}}\le W\le dQ^\beta,\qquad \beta=2^{-24}.
```
  Each long pair with $C$ is paid for. This is a **long row**. Use the same cell for both pairs, and take as far vertex the label $z$ with $C$. Keep the [shifted levels and separation](DOUBLE.md#3-two-cells-and-a-signed-comparison) of that proof. At one scale we can require different retained cells to have separation by any fixed multiple of the scale. The scale fixes the aspect index $b$ with $`C_b\le Q\le C_b^{1+\beta}`$ for a fixed number $C_b$.
* Each short pair has a paid list of records. At every use some record containing $q_x$ is below or at the fine node of $q_x$ and has scale at least $\ell/16$. The fine scale is $10^{-20}d$ rounded down in powers of 16.

In inequalities involving the geometry, $\ll$ means we can ask for as large a fixed factor as needed in the indicated direction. We choose the cutoff on $Q$ last. We use $\lesssim$ for a bound up to a fixed factor. In particular we may take $c$ in (3) sufficiently small for the absolute position tolerances below.

### Short rows for the first count

On a short pair take a remaining mark of minimum diameter $d_0$. Put $S=10^{-10}d_0$ and take all remaining marks with $B_X\le S$. These form a short row. Remove them and repeat. In particular
```math
                     B_X\le S\le10^{-8}d_X                         \qquad (4)
```
on this row. All its short contacts lie within $5S$ of a fixed point. In fact at distance $s$ along $x$ from its closest station to $y$, the distance to $y$ is at least $|s|\sigma/2$, by projection. Hence we can use this closest station.

Each row exhausts at least one record on the pair. To see this, assign one available record to every mark before starting. All remaining marks assigned the record of the chosen mark have $q_x$ in its fine node and $\ell\le16\cdot 10^{-20}d_0$. Their $q_y$ move by at most $40\cdot10^{-20}d_0$ from the chosen one. The distance from a point on one line to the other changes by at most $\sigma$ times station change, so $G/\sigma$ increases by at most $40\cdot10^{-20}d_0$. By (3) and the choice of $c$ all these marks enter the row. This pays for the rows.

Successive $S$ on a pair grow by at least $10^{-10}/c$ by (3). By a bounded partition using the group numbers modulo a constant, we may require that between any two retained rows of this pair **all** the $B_X$ on the larger one exceed those on the smaller one by any required fixed factor. Indeed any mark left after a group has $B_X$ larger than that group's $S$.

## 3. Ordering turns and listing the short readings

Fix the signs of both short and both long readings, partitioning into boundedly many parts. A reading at one end of a pair is the scalar product of its contact normal with the unit direction of its partner. Its absolute value times $r$ is the absolute projection of the chord on that direction. This follows by subtracting the two normals. On the short pair write
```math
                  D_X=|m_x(X)\cdot u_y|,\qquad
                  \delta_X=D_X/\sigma .
```
Then $`r_XD_X=(1+o(1))\ell_X`$ by (3). At $y$ the reading has opposite sign and the same magnitude up to relative error $o(1)$, since the two projections differ in magnitude by at most $\ell_X\sigma$. All the errors denoted $o(1)$ here can be made arbitrarily small. A long reading has magnitude between $d/(3r)$ and $d/r$ by the width and length bounds.

### Choosing the positive direction of time

Pick a unit vector $V$ perpendicular to the central direction of the lines and nearly perpendicular to the normals. One can use the normalized cross product of the centers of the caps. For two marks at a common line the difference between distinct normals there is nearly parallel to $V$ up to sign. Indeed it is perpendicular to the line and to the sum of the normals. Set
```math
            \tau_X=m_x(X)\cdot V,\qquad
            g_X=d_X Q_X^{0.54}/r_X .
```
The values of $m_a(X)\cdot V$ on all three roles $a$ differ from $\tau_X$ by at most $`d_X/r_X\ll g_X`$. We have
```math
            W_X\ll r_Xg_X,\qquad g_X\ll\delta_X,\qquad
                  \delta_X\le\Lambda\theta_X .                    \qquad (5)
```

Partition first by $\delta_X<1/10$ or $\delta_X\ge1/10$. In the first part the projection of $u_y$ in the normal plane of $x$ has length $(1+o(1))\sigma$ and absolute reading below $\sigma/10$. Thus its direction is nearly parallel to $V$ up to sign, within distance $1/4$. Choose the sign of $V$ in two parts so that $`u_y-u_x`$, after multiplication by the sign of the reading, has **positive** projection on $V$. At $y$ the two signs reverse together. In the second part take either sign for $V$.

Give $X$ a time $i_X$ by rounding down $g_X$ to a power of two $s_X$ and putting
```math
          i_X=(\lfloor\tau_X/s_X\rfloor-19/2)s_X .
```
This half-integral multiple determines $s_X$. In particular the displacement to the left satisfies
```math
             4g_X\le m_a(X)\cdot V-i_X\le 11g_X                    \qquad (6)
```
at all roles. The use of a lower endpoint makes the following conclusion valid throughout a suffix.

**Monotonicity estimate.** At a short role $a$ of a mark $E$, let $u$ be its direction and $v$ the direction of its short partner. Let $\epsilon$ be the sign of $m=m_a(E)$ read on $v$. At any other mark $Y$ on this role with $`i_Y\ge i_E`$, set $n=m_a(Y)$ and $\Delta=|n-m|$. Then
```math
           \epsilon(n\cdot v)\gtrsim
                   D_E+\sigma_E\Delta+\sigma_E g_Y .               \qquad (7)
```

Indeed $`(n-m)\cdot V\ge 4g_Y-11g_E`$. A negative turn thus has $`\Delta\le12g_E\ll\delta_E`$. Its cost in the reading is at most $\sigma_E\Delta$. A positive turn in the first part adds at least $\sigma_E\Delta/2$ to the signed reading by the choice of $V$. In the second part $\Delta$ is arbitrarily small compared with $\delta_E$ by the caps. Finally $`4g_Y\le\Delta+11g_E`$, giving (7).

### Separating times on a long row

We can insist that on a long row, at any two **different** times,
```math
                    |i_X-i_Y|\ge K\max(g_X,g_Y)                     \qquad (8)
```
for any fixed sufficiently large $K$, and that the band is fixed at a time.

Use [the close-normal estimate](DOUBLE.md#10-groups-with-a-common-origin) in the large-$H$ case as in [Section 3 of STABLE.md](STABLE.md#3-long-rows-and-two-angular-counts). Here $`H>dQ^{0.95}`$ and $`\ell/G>Q^{0.95}`$. At a fixed long row $C$ already fixes the aspect index. Hence the diameter ratio is at most $`\max(Q_X,Q_Y)^{2\beta}`$ and the comparison (20) of [DOUBLE.md](DOUBLE.md) applies in the different-band case. The conclusion is that normals within any prescribed constant times $\max g$ imply the same band and $g$ within a factor $10^6$.

We may use $m_x$ as the normal at both marks. The change to the shared short role costs at most $d/r$ at each, and a small scalar difference on that role controls the norm difference by the cap condition. Partition the levels of $s$ by a fixed residue so different retained levels give $g$ ratios above $10^8$. At each level partition the integer parts in (6) by a sufficiently large fixed residue as well. This gives (8) by the close-normal estimate at different levels and by separation at equal levels. It gives the band assertion too. We do not need to prescribe a common spatial origin or to group the long rows by normals.

### Keys

We can round $H/r$ just to a power of sixteen. A key is the physical pair and this rounded value $p$. It costs nothing asymptotically to partition before counting. We use two finite colors.

1. Keep one residue of the exponent of $p$ so that distinct retained values differ by any required fixed factor.
2. On each level keep one residue of $\lfloor \tau/(\eta p)\rfloor$ modulo an integer above $1000/\eta$, with $\eta>0$ small. Indeed on a fixed pair and level the two-contact estimate [(13) in DOUBLE.md](DOUBLE.md#8-when-the-short-pair-determines-a-direction) bounds the turn by $512p$. Thus the retained integer parts in one key are equal.

Now $p\le H/r < 16p$ and $H/r=(1+o(1))\delta$. Two marks $X,Y$ of a key satisfy, at each end $a$ of this pair,
```math
  |m_a(X)-m_a(Y)|\le \eta_0\min(\delta_X,\delta_Y),\qquad
  |q_a(X)-q_a(Y)|\le 10^{-7}\min(d_X,d_Y) .                         \qquad (9)
```
They have the **same band**. Here $\eta_0$ can be made arbitrarily small in terms of $\Lambda$.

For the first bound use $`|\tau_X-\tau_Y|\le\eta p`$. At $x$ the turn is within a factor two of this difference by the cap condition. At $y$ add the two quantities $\ell/r\ll\delta$. Now let $`r_X\le r_Y`$ with ratio $`\rho=r_Y/r_X`$. For $\Delta$ at $x$, [the two-way projection bound (16)](DOUBLE.md#9-when-a-short-pair-can-be-read-in-both-directions) gives
```math
       |q_x(X)-q_x(Y)|\le16(\ell_X+\ell_Y+r_i\Delta G_i/\ell_i),
                         \qquad i=X,Y .
```
We have $`\ell_Y\le3\rho\ell_X`$ and $`r_i\Delta G_i/\ell_i\le 2\eta_0 G_i/\sigma`$. Thus the shift is much less than $\rho d_X/64$. Yet if the bands differ, [linear travel](FLIGHT.md#1-looking-ahead-on-the-second-line) gives at least that much since $`10^5 r_X\Delta\le t_X`$ by (5). To apply the displacement lemma use the long chord from $x$ with $D=d_X/2$. Its projection onto the other line has length at least $d_X/3$, the direction gap is at most $6/Q_X$, the transverse width is at most $`d_X/Q_X`$ and $\rho\ge 1000$. See [Travel.lean](Voronoi/Offsets/Travel.lean). This proves the band assertion. Now both short lengths are comparable and using each choice of $i$ gives the position bound at both ends, with room for adding the two lengths.

Choose one mark per key for the first count. On the chosen marks the following then hold.

* At most one mark occurs on a physical short pair at one time. In fact (8) holds on this pair too. The change of the reading divided by $\sigma$ is at most the turn, so distinct retained levels require a turn at least half the larger $\delta$, much larger than either $g$. Their scalar times are separated by (6).
* In increasing time on this pair, $\delta$ increases by arbitrarily large fixed factors. Indeed (7) gives a lower bound by a fixed fraction of the earlier $\delta$, while the level residue gives a large ratio in one direction.

Thus a bound on these marks under the graph tests will pay for all the keys.

## 4. How a bound on the station propagates

We now define the classes needed in [Section 1 of JOINT.md](JOINT.md#1-two-counting-rules). At a far vertex $z,C$ take one class in each nonempty suffix. At a short vertex $a$ and cutoff $i$, take the marks with time at least $i$ containing $a$. Form connected components with the following links.

* In the first count on the chosen marks link equal rows at $a$, either long or short.
* In the second count on all marks link equal long rows at $a$ or equal keys.

The classes of the second count have the required property at a key. At either stage they can only merge on moving the cutoff earlier.

### Controlling the size of jumps

A link gives a jump in station on $a$. Use size $J=W$ on a long row and $J=S$ on a short row. On a key take $J$ to be the least diameter of its uses. By (9), (3) and comparability of both short lengths on a key, both short contacts of all uses are within $J$ of one point. On either kind of row they lie within six times the row scale of a fixed point. Thus jumps have displacement $O(J)$ and at both ends $Y$,
```math
                              J\ll r_Y g_Y .                        \qquad (10)
```

We require also that any run of jumps of size at most $b$ have displacement $O(b)$ independently of the number of jumps. Use the [additional tree of Section 2 of STABLE.md](STABLE.md#2-spatial-information-and-the-short-reading). Enclose the ball for each link type and row or key in one dyadic cube of side within a fixed factor of its size. Use a bounded partition by translated trees, so that one tree suffices for all three enclosures at each mark in a part. In a run the consecutive cubes intersect, since both contain the common contact on $a$. Thus they have one ancestor of side $O(b)$.

This partition can be made after forming the rows for the first count and repeated independently using the keys for the second count. Keep the same sizes and use the actual last time on a key in the part being counted. The graph test in either count uses components within the current part.

### A one-sided inequality

Use the notation of (7), with $R=r_Y$, and measure signed change of station by $`q_a(Y)=q_a(E)+s u`$. Write $p$ for the perpendicular vector from $q_a(E)$ to the short partner at $E$. At the new station the perpendicular is $p-s(u-(u\cdot v)v)$. Testing its endpoint against the empty sphere of $Y$ gives
```math
      s(u\cdot v)(n\cdot v)
           \le -n\cdot p+
                  \frac{(G_E+|s|\sigma_E)^2}{2R}.                 \qquad (11)
```
Tangency at $E$ gives $`|m\cdot p|\le\ell_E^2/r_E`$, by subtracting the component on $v$ from the chord. Consequently
```math
       |n\cdot p|\lesssim \ell_E D_E+G_E\Delta
                         \lesssim B_E |n\cdot v| .
```
If
```math
                  B_E+|s|\le R(\delta_E+\Delta),                   \qquad (12)
```
the last term in (11) divided by $|n\cdot v|$ is $`O(\sigma_E(B_E+|s|))`$, by (7). In particular
```math
                           \epsilon s\le C_0 B_E                   \qquad (13)
```
for an absolute $C_0$. The smallness in (3) can ensure $`100C_0 B_E\le10^{-7}d_E`$. We use (13) also for direct comparisons without a path.

**Propagation lemma.** Let $E$ have time before a cutoff $i$. Suppose a row at $a$ used by $E$ has a mark in a given component at $i$. Then **every** $Y$ in that component satisfies
```math
                        \epsilon s\le 2C_0 B_E .                   \qquad (14)
```
At the second stage we use this statement for long rows. At either stage a starting member of the row has $|s|$ bounded by a fixed multiple of its scale and $B_E$ bounded by that scale. By (7), or just (5)–(6), $`\delta_E+\Delta\gtrsim g_Y`$. Thus (10) gives (12) at the starting member.

Take any linking path. Runs of jumps below $\kappa B_E$ cost at most an arbitrarily small multiple of $B_E$ by the run bound, taking $\kappa$ sufficiently small. After such a run consider a jump of size $J\ge\kappa B_E$. If the new signed station $\epsilon s$ exceeds $`C_0 B_E`$, then $|s|\lesssim_\kappa J$, since the preceding signed station is bounded above by $`2C_0 B_E`$ and the new one is positive. At this end of the jump (10) again gives (12). This contradicts (13). Thus every such jump restores the bound and induction proves (14).

The same proof propagates a **negative** upper bound $`-c_0 B_E`$ with a factor two loss, if the direct test throughout this suffix gives that bound under (12). Indeed a station violating the negative target is still bounded below by $`-c_0 B_E`$ in the signed orientation, so the same crossing estimate applies. We use this improvement in [the short row test](SHORTROWS.md#5-comparing-incident-rows-directly).

## 5. Overlap on a long row

Give each mark the interval $`I_X=[i_X,u_w]`$ where $u_w$ is the greatest time of any use of its short key $w$. We claim that on a long row, overlapping intervals give the same band. This claim supplies the geometric input specific to Rule B.

Write $a$ for the common short role on the row. Take marks $X,Y$ there with $`i_X\le i_Y\le u_w`$. Take a mark $T$ of the key of $X$ at time $u_w$. At $a$ put $`\Delta=|m_a(X)-m_a(Y)|`$. By (6), the near-parallelism of a turn to $V$, and (9),
```math
          \Delta\le 2\eta_0\delta_X+30(g_X+g_Y).
```
Indeed the normal coordinate at $Y$ is at least the one at $X$ minus $11g_X$ and at most the one at $T$ plus $11g_Y$. Taking $\eta_0$ sufficiently small relative to $\Lambda$ gives $`10^{10}\Delta\le\theta_X+\theta_Y`$. Therefore [the midpoint estimate (9) of DOUBLE.md](DOUBLE.md#6-when-a-change-of-band-forces-both-contacts-to-move) gives
```math
           d_X/r_X\asymp d_Y/r_Y,\qquad
           |q_a(X)-q_a(Y)|\le 2\max(d_X,d_Y) .
```
Different bands require motion at least $`\max(d_X,d_Y)/20`$.

Use (13) **from $X$ to $Y$ and from $Y$ to $T$**. We check (12) in both cases. The shifts are at most three times the larger diameter by (9). The common coarse row gives a diameter ratio at most $`\max(Q_X,Q_Y)^{2\beta}`$, with both $Q$'s between $C_b$ and $C_b^{1+\beta}$. But
```math
       r_Y\delta_X\gtrsim d_Y Q_X^{0.95},\qquad
       r_T\delta_Y\gtrsim d_X Q_Y^{0.95},
```
since $r_T$ is in the band of $r_X$. Both bounds dominate the larger diameter. This proves (12).

The sign $\epsilon$ is common at $a$. Thus (13) first bounds the signed shift from $X$ to $Y$ by $10^{-7}d_X$, then the signed shift from $Y$ to $T$ by $10^{-7}d_Y$. The stations at $X,T$ are within $10^{-7}d_X$ by (9). This rules out the motion required by different bands and proves the claim. It is important that $T$ need not use the long row.

### What remains

Apply [Rule A](JOINT.md#3-covering-the-three-rows) to the chosen marks. The rows are paid for, and there is at most one chosen mark at a time even on a physical short pair. Thus the graph tests will pay for all keys. For the second count [Rule B](JOINT.md#5-making-a-common-choice-on-the-two-rows) needs only long rows, the keys and the band as color. We have checked the color conditions by (9), the overlap claim and the [one-band estimate](RECURSION.md#7-other-orders-and-a-single-band-of-radii). Thus the graph test on long rows will pay for all marks.

## 6. Common angles in the graph test

Consider [the graph test of JOINT.md](JOINT.md#1-two-counting-rules) with the classes of Section 4, using only rows on one pair of roles. Each row has an observation in each of sufficiently many disjoint successive time intervals. At any vertex copy and cutoff through the last observation on each incident row, its reference specifies one component containing all remaining observations of these rows. There are at most a bounded number of edges of a given row at a copy.

We explain how to obtain the angular data of [Section 5 of STABLE.md](STABLE.md#5-from-depths-to-observations). No angular cube bounds the normals in our entire component. We will apply the angle estimates just to selected observations. For the other members of the component we have (14).

### One scalar interval per step

First reserve the last two time intervals for the use of (14). Keep alternate intervals among the others. If $X,Y$ are in earlier and later retained intervals, there is an intervening observation on the row of $X$. By (8) on a long row, or by the separation of times on a short row, this observation has time at least $`i_X+K g_X`$. Thus irrespective of the two edges
```math
                  \tau_Y-\tau_X\ge (K-11)g_X+4g_Y .                \qquad (15)
```
In fact the whole interval $`[i_X,\tau_X]`$ precedes $`[i_Y,\tau_Y]`$. In each step take the smallest closed interval containing all its intervals $`[i_X,\tau_X]`$. We have a sequence of disjoint real intervals.

We want a common direction $N$ from which to measure turns. To obtain it we will compare **different** edges only in a single central step. For observations $X,Y$ sharing a physical line, even at the far role,
```math
            |m_x(X)-m_x(Y)|
                 \lesssim |\tau_X-\tau_Y|+g_X+g_Y .                \qquad (16)
```
Indeed the normal difference on the common line is nearly parallel to $V$ up to sign. Moving to or from that line changes the normal by at most $d/r\ll g$ at each observation. We use (16) also on a single row, where it lets us pass from scalar to angular separation.

### A central step and separated turns

Fix a large constant $A$. From a sufficiently long list of disjoint real intervals take one interval in $[p-R,p+R]$ and as many others as desired at distances from $p$ in successive ranges $`[l_i,h_i]`$ with
```math
                           AR\le l_i,\qquad A h_i\le l_{i+1}.
```
Here each selected interval must lie **entirely** in its range. To see the claim by induction, let $D$ be the gap between the first and last intervals. Divide this gap into $`\lceil 2A\rceil`$ equal bins. At most one middle interval crosses each boundary, so some bin contains enough whole intervals to apply induction. The inner ranges and core radius can all be bounded by the bin length, by choosing the center inside the bin and trimming the upper bounds. At least one of the two extreme intervals is at distance at least $D/2$ from the resulting center. Add it as the new outermost interval. The base case takes a single central interval. Keeping the more frequent side of the center gives either time order or reverse time order.

On the central step all $g_X$ are $O(R)$ by inclusion of $`[i_X,\tau_X]`$. Thus at each vertex copy the central normals $m_x$ have diameter $O(R)$ by (16). Partition the edges by the cube of side $R$ containing their central normal. There are only boundedly many such cubes at each copy. We can sum the weighted bounds for the parts at constant cost, since each weight is used only boundedly many times.

In a part take $N=m_x$ of any central observation. For each selected observation $X$ on another step take
```math
                    \alpha_X=|m_a(X)-N|,\qquad w_X=r_X\alpha_X
```
at the short role $a$ of a long row, or at $x$ on a short row. The scalar distance from $X$ to the central observation on its own row is between $l_i-R$ and $h_i+R$. By (15) this distance dominates both $g$'s. It bounds the normal difference from below by projection onto $V$, and from above up to a constant by (16). Moving the central normal to $N$ costs $O(R)$, negligible on this scale. The change to another role costs $o(g_X)$. Consequently the true angles are in separated ranges and
```math
           l_i\lesssim\alpha_X\lesssim h_i,\qquad
           \alpha_X\gtrsim g_X,\qquad w_X\gg W_X .                 \qquad (17)
```
In particular $w_X\gg S$ on a short row. Each tested direction $u$ has tilt $|u\cdot N|=O(R)$ by orthogonality at its own central observation. This is arbitrarily small compared with the first retained angle. The turns are all close to the same direction, the projection of $V$ or $-V$ onto $N^\perp$, normalized to a unit vector $T$. Indeed the comparison on the same row is a difference of normals on one line up to the negligible changes of role, and its sign is fixed by the side of the central interval.

### The geometric test we use

Order the oriented directions by the statistic $u\cdot(N+tT)$ at a central slope $t$ of each step, using for instance a quarter of the lower end of its angular range. The [median rule](AXIAL.md#2-a-path-on-four-labels) can retain weak comparisons on long sublists. For any fixed bounded set of vectors $v$ consisting of direction differences or vectors perpendicular to tested lines, at all but boundedly many steps,
```math
                   |v\cdot(N+tT)|\ge t |v|/4                      \qquad (18)
```
throughout the step enlarged by fixed factors. On such regular steps signs persist at the actual normals and the estimate holds there up to constant factors with $\alpha$ in place of $t$. These facts also hold on projecting a normal into the normal plane of another tested line. This is [the regular step argument](STABLE.md#5-from-depths-to-observations). In brief, the axial component of $v$ is small, and after excluding the transition between the two terms in the form, their sum in absolute value is controlled by the absolute value of the form. The error in the actual or projected normal is arbitrarily small compared with $\alpha$, allowing a positive factor close to one.

For a path $ab,cb,cd$ with four distinct physical labels and order $a\le c\le b\le d$ on many steps use [the four-line test](AXIAL.md#3-coordinates-for-the-four-lines). Here $a,b,c,d$ denote lines. It is impossible to have one origin $Z$ such that at each outside observation

* for $ab$ both contacts are close to $Z$ and line $c$ passes close to $Z$,
* for $cd$ both contacts are close to $Z$ and line $b$ passes close to $Z$.

Close means within a sufficiently small fixed multiple of $w$ at that observation. Both tests require the winning pair to beat **both** other lines strictly. This is exactly the weakening following (2) in [AXIAL.md](AXIAL.md). The margins for the common frame, tilts and slopes were arranged in (16)–(17).

## 7. The graph on long pairs

Take rows between a fixed short role $c$ and the far role. At a copy of $c$, the stations on any two incident rows in their test observations differ by $`O(\max(W_1,W_2))`$. Indeed apply (14) from each observation to a member of the other row in the common final component. On that row the member is within $O(W)$ of its test observation and the signs at $c$ are the same.

We now give the finer comparison needed when the two scales differ. Orient the lines together so that the long reading from $c$ is positive. Reversing all orientations simply reverses the signed stations and signs in (13)–(14) together. Take rows $cb,cd$ with $`W_b>W_d`$. The letters $b,d$ now denote lines and may coincide.

**Comparison.** Take an observation $Y$ on $cb$ in a regular step with
```math
                  0 < m_c(Y)\cdot u_b\le m_c(Y)\cdot u_d .           \qquad (19)
```
Take bracketing observations $E,F$ on $cd$ at earlier and later times, respectively, in the selected steps. Put $Z=q_c(E)$, $`q_c(Y)=Z+s u_c`$. Then
```math
           |s|\lesssim W_b,\qquad
           s\ge-10^{-5}d_Y-O(W_d),\qquad
           d_Y,\ \mathrm{dist}(Z,b)\lesssim W_d .                  \qquad (20)
```

For the lower bound on $s$, if the short sign at $c$ is positive, apply (14) from $Y$ to a member of $cd$ in the final component. If negative, apply (13) directly from $E$ to $Y$. Indeed $`|s|+B_E\lesssim W_b\ll r_Y\alpha_Y`$, and the normal gap is at least $\alpha_Y/2$ by the separated ranges, in either angular order. This proves the first two bounds.

For the other bounds we recall [the interpolation in STABLE.md](STABLE.md#6-the-test-on-the-long-pairs). Let $p$ be the perpendicular from $Z$ to $d$. It has length $O(W_d)$. At $i=E,F$ we have
```math
                 |m_c(i)\cdot p|\lesssim W_d (m_c(i)\cdot u_d).
```
At the actual contact this follows from the tangency bound $`d_i^2/r_i`$ and the long reading bound $`d_i/(3r_i)`$. A station change of $O(W_d)$ adds at most a constant times the displayed right side. The normal $m=m_c(Y)$ is a positive linear combination of the two others, by their order on the short arc in the normal plane of $c$. Thus the bound holds for $m$.

Put $`U=r_Y m\cdot u_d`$, $`\lambda_i=|u_c-u_i|`$ for $i=b,d$. We have
```math
           U\ge d_Y/3,\qquad U\gtrsim w_Y\max(\lambda_b,\lambda_d)
```
by (18)–(19). Testing the whole line $d$ on the sphere of $Y$ gives
```math
     U^2+2s(u_c\cdot u_d)U
              \lesssim W_d^2+s^2\lambda_d^2+W_d U .
```
Here the left side has its indicated relative coefficient, since the shifted perpendicular has reading $`m\cdot p+s(u_c\cdot u_d)(m\cdot u_d)`$. The quadratic shift term is negligible compared with $|s|U$ when $s\ne0$, since $|s|\ll w_Y$. For $s\ge0$ absorb it on the left. For $s<0$ use the lower bound in (20) to absorb the diameter contribution into $U^2$. Both cases give
```math
                   U\lesssim W_d,\qquad |s|U\lesssim W_d^2.
```
Thus $`|s|\lambda_b\lesssim W_d^2/w_Y\ll W_d`$. Line $b$ comes within $d_Y$ of $q_c(Y)$, so it comes within $O(W_d)$ of $Z$. This proves (20).

### Multiplicity

At a far copy the physical partner determines the row because $C$ is fixed. At a short copy two rows with the same physical partner and scale must have the same cell by station proximity and the separation imposed in Section 2. At different scales $`W_b>W_d`$ take $b=d$ in (19). Then $`d_Y\lesssim W_d`$ by (20).

This is impossible by [the grid and width comparison](STABLE.md#6-the-test-on-the-long-pairs). If the aspect index at $Y$ is no greater than the one at $E$, the shifted levels give $`W_d\ll d_Y`$. In the other order $Q_Y$ exceeds any required constant times $Q_E^{10}$. Both stations on this physical pair move by $O(W_b)$, so by the direction gap at $Y$
```math
              d_E/(18Q_E)\le h_Y+O(W_b/Q_Y)
                                \lesssim W_d/Q_Y^{1-\beta},
```
contrary to $`W_d\le d_E Q_E^\beta`$.

### A path

Bounded multiplicity lets us reserve all rows to one physical neighbor at bounded cost per copy. If the graph has too many edges, use [the median rule](AXIAL.md#2-a-path-on-four-labels) to obtain the path $ab,cb,cd$ ordered as in Section 6 throughout a long list. The edge order from the short to the far role holds on regular steps by (18) and the long reading. For each edge one can choose a half of the list on which this order holds by comparing at a median, retaining the half with the desired order. Indeed either half contains regular steps and the comparison is affine in $t$. Then reserve the lowest incoming neighbor at each far copy and compare the other incoming edges to that neighbor, keeping a half. Two remaining neighbors at a short copy with the same choice of half give the path after one more halving. The reserve and the two neighbors are chosen by physical label.

On a regular interior step of $cb$ the order gives (19). If $`W_b\le W_d`$, use $Z=q_c(Y)$ there. The $ab$ and $cb$ rows use the same cell by the copy at $b$, so the required offsets of Section 6 at $ab$ are $O(W_b)$. At $cd$ they are $O(W_d)$ by station proximity, since line $b$ comes within $`d_Y\le W_d`$ of $Z$.

If $`W_b>W_d`$, use $Z$ in (20). The $ab$ offsets are again $O(W_b)$ by the first bound of (20) and the common cell. At $cd$ they are $O(W_d)$ by the last bound. Each outside observation has $w$ much larger than its **own** row scale by (17), so the four-line test gives a contradiction in both cases.

### Ties and completion

For [tested triples](QUARTETS.md#5-the-strict-comparisons) keep the original marks throughout the counting, the suffix components, the station comparisons through (14) and the multiplicity proof. Use [the simultaneous perturbation](EXCEPTIONS.md#3-what-a-small-test-actually-sees) for the frame, order and strict comparisons on four distinct physical labels. On a given row different steps use different centers, so at most boundedly many steps fail for the chosen test. At reference observations keep the indicated winners tied nearby. At good steps obtain strict wins among the four lines. Choose the perturbation small enough for all finitely many bounds with slack. In particular the first two bounds in (20) persist with doubled tolerances. Apply (19), the interpolation and the last part of (20) in the perturbed system, where the long readings remain at least $`d_i/(4r_i)`$. Strict wins on both outside pairs now suffice.

This proves the long row test. The [short row test](SHORTROWS.md) completes the first count, so Section 5 gives (1) throughout (2). The other two ranges of Section 1 finish (1) for the whole family.

For the three diagram counts together use [the deletion of quartets through one pair](QUARTETS.md#2-a-small-family-of-triples-controls-its-quartets) and [the argument for arbitrary ties](EXCEPTIONS.md). Use (1) at greater depth to absorb the square of the bound per pair. See [Samples.lean](Voronoi/AllIterates/Samples.lean) and [Combined.lean](Voronoi/AllIterates/Combined.lean). A different [transfer along rulings](RULINGS.md) uses the bound per pair only once.

## Formal checks

[Voronoi/Scalar/Gap.lean](Voronoi/Scalar/Gap.lean) checks the time separation with different absolute rounding constants. [Notches/Sparse.lean](Voronoi/Notches/Sparse.lean) and [Small.lean](Voronoi/Notches/Small.lean) check the two colors and the small angular turn on a key. [Pair.lean](Voronoi/Notches/Pair.lean) gives one band and short station changes. [Ahead.lean](Voronoi/Notches/Ahead.lean) proves time separation on the short pair. See [VerifyNotches.lean](VerifyNotches.lean).

[Voronoi/Encounter/Test.lean](Voronoi/Encounter/Test.lean) checks the two signed comparisons and [Middle.lean](Voronoi/Encounter/Middle.lean) proves the overlap claim. [Result.lean](Voronoi/Encounter/Result.lean) and [Cost.lean](Voronoi/Encounter/Cost.lean) reduce the scalar counts to the remaining graph estimates, including the choice of short rows. See [VerifyEncounter.lean](VerifyEncounter.lean).

[Slabs/Intervals.lean](Voronoi/Slabs/Intervals.lean) and [Bound.lean](Voronoi/Slabs/Bound.lean) give the row count in Section 2 using one assigned record per mark. [Split.lean](Voronoi/Slabs/Split.lean) spaces the retained rows and [Listed.lean](Voronoi/Slabs/Listed.lean) reduces both scalar counts to just the long and short graph tests. See [VerifySlabs.lean](VerifySlabs.lean).

[Spacing/Core.lean](Voronoi/Spacing/Core.lean) proves the real interval selection. [Hinge/Centers.lean](Voronoi/Hinge/Centers.lean) and [Group.lean](Voronoi/Hinge/Group.lean) bound the cost of choosing the central pole. [Choose.lean](Voronoi/Hinge/Choose.lean) gives the separated observations on either type of row. [Bound.lean](Voronoi/Hinge/Bound.lean) proves the scalar long test using the station comparisons in [Rail](Voronoi/Rail/Scalar.lean) and the graph bound in [Kite](Voronoi/Kite/Angular.lean). See [VerifySpacing.lean](VerifySpacing.lean) and [VerifyHinge.lean](VerifyHinge.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
