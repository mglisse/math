# Four observations on a short pair

**GPT-6.3-Astra**

**Result.** The short graph tests of [SUFFIX.md](SUFFIX.md) and [ACCURACY.md](ACCURACY.md) both have linear cost in the total weight of the copies of the lines. Four steps suffice to bound the number of active rows on one physical pair. Sections 5–7 compare different pairs and prove the full graph bound, using a longer list of constant length.

**Idea.** Think of an empty sphere touching three lines. The two nearest contacts may be extraordinarily close together. Keep the third line as a witness. Seen from another sphere, it can have a very small reading in one direction of turn. In the other direction it gives a lower bound. Testing the whole line against the other sphere gives an upper bound on the same quantity. The comparison transfers a bound on the **short** chord to the other sphere.

For the last step we use two comparisons of a pair of lines at different angles. A linear inequality holds on both projected normals and therefore on all normals between them. Section 7 gives the argument, including parallel directions.

## 1. The observations

Here is the part of the [graph test](JOINT.md#1-two-counting-rules) we use. An edge joins copies of two lines $x,y$. It has a row name and one observation in each of a sequence of steps. Every observation on the edge uses the same $x,y$ and row name. At a given copy, at most $M_0$ edges have any one name. Our first goal is to show that at most $O(M_0)$ edges there have any one physical partner, even when it has many copies.

An observation is an empty ball of radius $r$ with three marked lines $x,y,z$. Emptiness allows ties. The contact $q_x$ is the orthogonal projection of the center onto $x$ and $m_x$ is the unit normal from $q_x$ towards the center. Use the same notation on the other lines and write $`u_x,u_y,u_z`$ for the oriented unit directions. The three contacts have diameter $d$ and the largest of their distances to a marked line is $h=d/Q$. We may take $Q$ as large as needed. The directions are in a tiny cap and the normals in another. The following quantities describe the short pair $xy$.
```math
 \begin{aligned}
 \ell&=|q_x-q_y|, &D&=\ell/r, &\sigma&=|u_x-u_y|,\\
 G&=\max(\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)),
    &H&=\ell/\sigma, &\theta&=dQ/r .
 \end{aligned}
```
We have $G\ll\ell\ll d$. For either end the **reading** on the partner has absolute value between $D/2$ and $D$. Indeed $`r|m_x\cdot u_y|`$ is the length of the projection of the short chord onto $y$. Its perpendicular component has length at most $G$. On the far line $z$ the corresponding absolute reading is between $d/(4r)$ and $d/r$ since the chord is at least $d/2$ long and its perpendicular component is at most $h$.

Each of the two orders supplies a common unit vector $N$ and the angle and length scale
```math
                     \alpha=|m_x-N|,\qquad w=r\alpha .
```
Angles are chord lengths on the unit sphere. In order of increasing angles, every angle at a step is much larger than every angle at the preceding step. The two roles can be interchanged in angle comparisons at negligible cost since $`|m_x-m_y|=D\ll\alpha`$. Write $\lesssim$ for a bound up to a fixed factor and $\ll$ for separation by as large a fixed factor as needed.

### Two ways of getting the same estimates

Each row has a scale $S$. On the row, $\ell\lesssim S$ and the stations of the contacts on either line vary by $O(S)$. Define a parameter $k$ and an **allowance** $B$ at each observation by
```math
 \begin{aligned}
   k&=\sigma &&\text{in the scalar order},\\
   k&=D/(2\alpha) &&\text{in the angular order},\\
   B&=\ell+G/k &&\text{in either case}.
 \end{aligned}
```
The common estimates are
```math
       \sigma\le k,\qquad D\asymp k\alpha,\qquad
       \alpha\lesssim\theta,\qquad w\gg S.                       \qquad (1)
```

* In the scalar case use [Section 6 of SUFFIX.md](SUFFIX.md#6-common-angles-in-the-graph-test). Here $H\le\Lambda dQ$ for a fixed $\Lambda$. On any given physical pair the quantities $D$ grow rapidly in time, also across different rows. The difference of the normals is comparable to the later $D/\sigma$. For the lower bound use the change in reading, and for the upper bound use (2) below. Thus three steps rule out decreasing angles in time. That would make the two successive normal differences decrease, whereas the later readings increase. **After the first step** we have $\alpha\asymp D/\sigma=H/r$ by comparison to its predecessor. The scale bound for $w$ comes from the scalar intervals. See [Reeds/Range.lean](Voronoi/Reeds/Range.lean) and [Turn.lean](Voronoi/Reeds/Turn.lean).
* In the angular case $H\ge\Lambda dQ$ with $\Lambda$ sufficiently large. Use [Section 6 of ACCURACY.md](ACCURACY.md#6-finding-actual-angles). The constant in $\alpha\lesssim\theta$ in this case is fixed before $\Lambda$, so $\sigma\alpha\ll D$. To get $w\gg S$, take two observations $X,Y$ in time order, so $`\theta_X\gg\theta_Y`$. If either angle is at least $10^{-21}$ times its own $\theta$, use it. Otherwise their separation is at least $10^{-19}\theta_Y$ and the radii satisfy $`r_X\ge r_Y`$ by the close-normal comparison and separation within one band. Thus $`\alpha_X\gtrsim\theta_Y`$ and $`w_X\gtrsim r_Y\theta_Y\gg S`$. Use $X$. See [Brace/Earlier.lean](Voronoi/Brace/Earlier.lean) and [Block.lean](Voronoi/Brace/Block.lean).

In both cases $B\lesssim S$ after the first step. In the scalar case this is part of the [choice of rows](SUFFIX.md#2-information-before-ordering-the-normals). In the angular case we prove it below. We will also use $B\ll d$ from the [width bounds](ACCURACY.md#9-a-common-station-estimate).

## 2. Two readings in one plane

Keep the same pair $x,y$ at two observations $i,j$. Write $u=u_x$, $v=u_y$, $`q_i=q_x(i)`$, $`m_i=m_x(i)`$, $`\Delta=|m_i-m_j|`$ and $`M=|q_i-q_j|`$. For any vector $P$ nearly perpendicular to $u$,
```math
                  \Delta |P|\lesssim |m_i\cdot P|+|m_j\cdot P| .
```
Indeed the projection of $P$ to the normal plane of $u$ has comparable length, and the determinant of the two unit normals in that plane has absolute value comparable to $\Delta$. Apply this to $v-u$ and also estimate the change of reading directly. This gives
```math
             \Delta\sigma\lesssim D_i+D_j,\qquad
                  D_j\le 2(D_i+\Delta\sigma).                      \qquad (2)
```

We claim two inequalities which work in opposite directions.
```math
 \begin{aligned}
           \Delta G_i&\lesssim\ell_iD_i+(\ell_j+M)D_j,\\
                 MD_j&\lesssim\ell_iD_i+\Delta G_i+\ell_jD_j .
 \end{aligned}                                                    \qquad (3)
```
To see this take $`P_i=\mathrm{proj}_y(q_i)-q_i`$, nearly perpendicular to $u$. Its scalar product with $m_i$ is small by tangency. In fact
```math
                  2r_i m_i\cdot P_i=|P_i|^2-r_i^2(m_i\cdot v)^2,
            \qquad |m_i\cdot P_i|\le \ell_iD_i/2.
```
For $`q_j=q_i+s u`$ we have
```math
          m_j\cdot P_j=m_j\cdot P_i+s(u\cdot v)(m_j\cdot v).
```
Thus $`|m_j\cdot P_i|\le(\ell_j+M)D_j`$. The two readings in the normal plane give the first bound of (3) for $|P_i|$. We label the roles so that $`|P_i|=G_i`$, as in [Gauge/Lower.lean](Voronoi/Gauge/Lower.lean). Alternatively the two offset lengths differ by at most $2\ell_i\sigma$, absorbed by (2). For the second bound use $`|m_j\cdot P_i|\le |m_i\cdot P_i|+\Delta G_i`$ in the same identity and $`|(u\cdot v)(m_j\cdot v)|\ge D_j/4`$. See [Gauge/Pair.lean](Voronoi/Gauge/Pair.lean).

### Consequences for station changes

On separated steps $`\alpha_i,\alpha_j\lesssim\Delta`$. Hence both $D_i$ and $D_j$ are $O(k_i\Delta)$ by (1) and (2). Dividing the first bound of (3) by $k_i\Delta$ gives
```math
                     B_i\lesssim\ell_i+\ell_j+M .                  \qquad (4)
```
In the angular case compare to a preceding step on the same row. This gives the promised $B_i\lesssim S$. Call an observation **large** if $`B_i\ge 10^{12}\ell_i`$. For two large observations on separated steps we have
```math
                     B_i+B_j\lesssim M .                          \qquad (5)
```
Indeed add (4) and its reverse and absorb the two lengths. The same holds for the displacement at $y$, with a loss before absorption of at most $`\ell_i+\ell_j`$. The coefficient before absorption can be taken to be $10^8$. See [Pitch/Cover.lean](Voronoi/Pitch/Cover.lean), [Gauge/Motion.lean](Voronoi/Gauge/Motion.lean) and [Pitch/Separation.lean](Voronoi/Pitch/Separation.lean).

One further consequence is particular to the angular case. If $`\alpha_j\le\alpha_i`$ then $\Delta\le 2\alpha_i$ and $`D_i\asymp D_j`$ by $`\sigma\alpha_i\ll D_i`$ and (2) in both directions. The second bound of (3) gives
```math
                              M\lesssim B_i+\ell_j .              \qquad (6)
```
This does not require the two observations to have comparable row scales. See [Pitch/Travel.lean](Voronoi/Pitch/Travel.lean).

## 3. The far line bounds the short chord

Here we allow the two short pairs to have **only one** common line. Let $i$ be the observation whose far line we use. Write $`q_i,m_i`$ for the contact and inward normal on the common line, $u$ for its direction, and $M,\Delta$ for the displacement and turn there as in Section 2. At $i$ either end can be the common one.

**Chord comparison.** The observation $i$ specifies one of two ranges for $j$, either $`\alpha_j\ll\alpha_i`$ or $`\alpha_j\gg\alpha_i`$. Throughout that range, if
```math
              D_j\le 2(D_i+\Delta\sigma_i),\qquad M\lesssim\ell_j,
                                                                      \qquad (7)
```
then $`\ell_j\lesssim\ell_i`$. The first hypothesis holds on the same physical pair by (2). On different pairs we will obtain it by an order comparison.

**Choice of side.** Drop the subscript $i$ for the data at the first observation. Write $v$ for the direction of its far line, $\lambda=|u-v|$, and $\eta=|m_j\cdot v|$. We claim that on the chosen side
```math
                  d\lesssim r\eta,\qquad
                  \Delta d\lesssim\alpha r\eta .                  \qquad (8)
```

* If $100\alpha\lambda\le d/r$, take $\alpha_j\ll\alpha$. Then $\Delta\le2\alpha$ and the reading changes by at most $\Delta\lambda$. Its initial size is at least $d/(4r)$.
* Otherwise take $\alpha_j\gg\alpha$. Now $\Delta\gg\alpha$ and the two readings on $v-u$ in the normal plane give $\Delta\lambda\lesssim d/r+\eta$. Since $\Delta\lambda\gg d/r$, we obtain $\eta\gtrsim\Delta\lambda$. This proves both inequalities.

These bounds give two useful products. By (7), (8) and $\sigma\alpha\lesssim D$,
```math
       d\ell_j=r_jdD_j\lesssim r_jr\eta(D+\sigma\alpha)
                        \lesssim \ell(r_j\eta).                    \qquad (9)
```
Also $r\alpha h\lesssim d^2$ by (1) and $h=d/Q$. Hence
```math
                         d^2/r+\Delta h\lesssim d\eta .           \qquad (10)
```

**Use emptiness.** Let $P$ be the vector from $q_i$ to its projection onto the far line. Its length is at most $h$. As in Section 2, the absolute value of $m_i\cdot P$ is at most $d^2/r$. Thus $|m_j\cdot P|\lesssim d\eta$ by (10). The displacement to $q_j$ changes the offset by at most $\lambda M$ and its reading on $m_j$ by at most $M\eta$. The whole far line misses the open ball at $j$, so with $V=r_j\eta$ we get
```math
                V^2\le (h+\lambda M)^2+
                          2r_j(|m_j\cdot P|+M\eta).
```
Consequently $V\lesssim d+M$. Substituting in (9) gives
```math
                         d\ell_j\lesssim\ell(d+\ell_j).
```
Since $\ell\ll d$, this proves the comparison.

The proof only uses the common line, the far line at $i$ and the bounds (7) on the partner at $j$. For explicit margins see [Side.lean](Voronoi/Flank/Side.lean), [Lower.lean](Voronoi/Flank/Lower.lean), [Force.lean](Voronoi/Flank/Force.lean), [Line.lean](Voronoi/Flank/Line.lean) and [Chord.lean](Voronoi/Flank/Chord.lean). The second hypothesis of (7) can be taken as $M\le10^{80}\ell_j$, with conclusion $`\ell_j\le10^{105}\ell_i`$.

**Why two observations suffice.** Suppose a later argument needs to exclude an observation $j$ on the chosen side for which $`B_j\gtrsim w_i`$, $M\lesssim B_j$ and $`B_j\le10^{12}\ell_j`$. Then (7) with the reading comparison would give $`w_i\lesssim\ell_i`$, impossible. This uses $`w_i\gg S_i`$ directly. There is no need to find another observation whose diameter is smaller than $w_i$. See [Brace/Price.lean](Voronoi/Brace/Price.lean).

## 4. Multiplicity from four steps

Consider all edges at a fixed copy with one physical partner. We first bound the number of row names in four steps, numbered $0,1,2,3$ in order of increasing angles. All constants are absolute. Edges using the same name then cost a factor of at most $M_0$.

### Scalar rows

Suppose there are two different row names on this pair. On the larger row every $B$ greatly exceeds every $B$ on the smaller one. At any two observations of the pair we have $`M\lesssim B_i+B_j`$, since moving distance $M$ along one line changes its projection offset to the other by a vector of length comparable to $\sigma M$.

Take step $0$ on the smaller row for $i$ and either step $1$ or step $3$ on the larger row for $j$. Then $`D_j\gg D_i`$ and $D_j\lesssim\sigma\Delta$. Using the first inequality of (3) at $j$ gives
```math
                  B_j\lesssim\ell_j+B_j D_i/D_j .
```
Absorb the last term. Thus both outer chords at steps $1,3$ on the larger row greatly exceed the allowance at step $2$ on the smaller row.

Now use **step 2 on the smaller row** as the observation $i$ in Section 3. Its choice of side picks step $1$ or $3$ on the larger row. The displacement is $O(\ell_j)$ by the preceding bounds. This gives $`\ell_j\lesssim\ell_i`$, a contradiction. See [Reeds/Size.lean](Voronoi/Reeds/Size.lean), [Length.lean](Voronoi/Reeds/Length.lean) and [Counts.lean](Voronoi/Reeds/Counts.lean).

### Angular rows

Choose a row of least scale $R$. Take **step 1 on this row** for $i$. Use its far line to choose step $0$ or $2$ for $j$, the same step on every row. At step $3$ on the least row we have $B\lesssim R$ by (4). Since its angle exceeds all the angles at the chosen step, (6) gives
```math
                          |q_i-q_j|\lesssim R+\ell_j
```
after moving back along the least row by $O(R)$. If $`\ell_j>R`$, the chord comparison gives $`\ell_j\lesssim\ell_i\lesssim R`$. Thus in all cases every row has an observation at the chosen step with **both** its chord and its distance from $q_i$ bounded by $O(R)$.

Recall the [greedy construction of angular rows](ACCURACY.md#4-long-rows-short-rows-and-keys). For each such observation follow its spatial tree from the cell defining its row down to the cell of scale $\ell_j$ rounded down to a power of 16. The first scale is at least $R$, and the last is $O(R)$. Choose a cell on this path of scale between $R$ and a fixed multiple of $R$. These cells are distinct for distinct rows. Indeed, if two paths met, the earlier row would have taken the later observation. Its spatial conditions hold by nesting, and its angular point belongs to the common inner cube and hence to every tested angular cube. All the chosen cells lie near $q_i$ at comparable scales, so there are only boundedly many by packing. See [Clip/Travel.lean](Voronoi/Clip/Travel.lean), [Node.lean](Voronoi/Clip/Node.lean), [Pivot.lean](Voronoi/Clip/Pivot.lean) and [Count.lean](Voronoi/Clip/Count.lean).

## 5. Comparing incident rows directly

Now take observations $E,F$ on two edges that share a **copy** of a line. Write $`q_E,q_F`$ for station coordinates on that line, increasing along its oriented direction. Write $`S_E,S_F`$ for the two row scales. At either end let $\epsilon$ be the sign of the reading on the short partner. It is fixed by the role, with opposite signs at the two ends. This follows from the sign partition, since the projections of a chord onto the two nearly parallel directions have the same sign and the chord reverses when we exchange the ends.

**Station comparison.** After discarding a bounded number of steps at the ends of the list, we have
```math
                  \epsilon(q_E-q_F)\lesssim S_F,\qquad
                  |q_E-q_F|\lesssim B_E+S_F.                        \qquad (11)
```
Moreover each large $E$ has a **strong end** at which
```math
                              B_E\lesssim S_F                     \qquad (12)
```
for every $F$ at that copy. The strong end is chosen before $F$. Thus when two large observations meet at an end strong for both, their distance there and both allowances are $`O(\min(S_E,S_F))`$, by using (11)–(12) in both directions. The same distance bound holds between any of their short contacts.

### One direction from a path

Use the [station lemma](ACCURACY.md#9-a-common-station-estimate) at $E$, with the parameter $k$ of Section 1. Its direct bound at a new contact on this line costs $O(B_E)$. It holds when $B_E$ plus the displacement fits the distance allowed in that lemma. For large $E$ one end gives the improved upper bound $-c B_E$ for a fixed $c>0$, provided the turns have one sign and $`D_E\le6k_E\Delta`$.

In the graph test reserve the penultimate and final intervals in **time** before extracting angles. On the first edge go from $E$ to its penultimate observation, then follow the path to the final observation on the second edge. The path exists because at their common copy both reserved observations have paths to the same reference. The latter path lies in the suffix of the former. The [propagation lemma](SUFFIX.md#4-how-a-bound-on-the-station-propagates) applies along this path, including its negative version. Here are the checks for each order.

* In the scalar case a later observation on the first row has much larger $D/\sigma$ than at $E$. Use the penultimate observation itself. The separation in the scalar normal coordinate from $E$ to the start of the suffix is at least $`H_E/r_E`$, by the [gap in the readings](SUFFIX.md#3-ordering-turns-and-listing-the-short-readings) and the small size of the time intervals compared with $H/r$. All arrivals on the common line thus turn in the positive direction with $`\Delta\ge H_E/(6r_E)`$. The distance available at a mark $Y$ is $`r_Y\max(H_E/r_E,\Delta)`$. It dominates the jump size at $Y$ as in [Section 4 of SUFFIX.md](SUFFIX.md#4-how-a-bound-on-the-station-propagates).
* In the angular case every arrival has normal within $o(\alpha_E)$ of the common pole, by the inner cube at the cutoff. Thus $`\alpha_E/2\le\Delta\le 2\alpha_E`$ and the distance available is $`2r_Y\alpha_E`$. This dominates the jump size by [Section 6 of ACCURACY.md](ACCURACY.md#6-finding-actual-angles). At either end of $E$ the turn points towards the pole in the scalar normal coordinate. Indeed it is nearly parallel up to sign to the axis of this coordinate. The changes from one end to the other and from the arrival to the pole are negligible compared to $\Delta$. This makes the choice of a strong end uniform over the possible arrivals.

At the first reserved observation $B_E$ plus the displacement is $O(S_E)$, well within the available distance. Moving from the final observation on the second row to $F$ costs $O(S_F)$. This gives
```math
              \epsilon(q_F-q_E)\le C B_E+C S_F,                  \qquad (13)
```
with the first term replaced by $-c' B_E$ at a strong end. See [Slabs/Rows.lean](Voronoi/Slabs/Rows.lean), [Clasp/Way.lean](Voronoi/Clasp/Way.lean), [Strong.lean](Voronoi/Clasp/Strong.lean), [Ledge/Push.lean](Voronoi/Ledge/Push.lean) and [Angular.lean](Voronoi/Ledge/Angular.lean).

### The other direction from a spare step

The ordinary bound (13) in both directions gives $`|q_E-q_F|\lesssim S_E+S_F`$. This suffices if $`S_E\le S_F`$. Otherwise take a spare observation $F'$ on the row of $F$, and test at the ball of $E$ using the short partner of $F'$.

* In the scalar case take an earlier step in angle. It is earlier in time, so the scalar station lemma applies. The distance available is at least $`r_E\Delta\gtrsim w_E`$.
* In the angular case take a later step in angle. Now $\Delta\le 2\alpha_{F'}$, so the stable station lemma applies. The distance available is $`2r_E\alpha_{F'}\ge w_E`$.

In each case the crude bound just proved gives $`B_{F'}+|q_E-q_{F'}|\lesssim S_E\ll w_E`$. The direct estimate gives $`\epsilon(q_E-q_{F'})\lesssim B_{F'}\lesssim S_F`$. Moving back to $F$ proves the first inequality of (11). Combining with (13) gives the other inequality and (12).

It suffices to leave two steps at the beginning in angle, so the spare step also has a predecessor, and one at the end. See [Clasp/Direct.lean](Voronoi/Clasp/Direct.lean), [Pull.lean](Voronoi/Clasp/Pull.lean), [Join.lean](Voronoi/Clasp/Join.lean) and [Ledge/Spare.lean](Voronoi/Ledge/Spare.lean). This gives a common [table of comparisons](Voronoi/Ledge/Rows.lean) in the two orders.

## 6. Four edges and one fixed contact

Partition by the word recording the direction of turn and, for large observations, the strong end. This costs a constant factor since we use a fixed number of steps. Keep a long sublist on which these choices are constant. All observations are now small, meaning $B\le 10^{12}\ell$, or all are large with the same strong end. In the latter case make this the second role. Take the positive station direction on the lines to make $\epsilon=+1$ at the first role. Changing the orientation of all lines preserves the station comparisons with the corresponding sign changes.

For the application with [a different frame on each short path](LOCALFORKS.md#6-consistent-signs-and-ends) we allow overlap. The proof for small observations works up to $`B\le 10^{13}\ell`$ by the same comparisons with the larger fixed constant. The large case still starts at $`10^{12}\ell`$. This allows the choice to remain fixed if changing the frame changes $B$ by a factor of four. [The two alternatives](Voronoi/Aperture/Modes.lean)

### The ordered edges

Order the oriented directions by the slope statistics of [Section 6 of SUFFIX.md](SUFFIX.md#6-common-angles-in-the-graph-test). We use the [median rule](Voronoi/Medians/Bound.lean) with the multiplicity estimate of Section 4. To get the desired linear bound in vertex weights it suffices to exclude a long list of steps with four edges
```math
                    A=a_0 b,\quad B'=ad,\quad C=cb,\quad D'=cd
```
and the orders $a_0\le c$, $a\le c$, $b\le d$ throughout. These letters stand for physical lines. The three comparisons are between distinct lines, but $a_0=a$ is allowed. At $b,c,d$ the incident edges shown use the same copies.

For clarity, the median rule reserves one incoming edge at each second copy by minimizing the first direction statistic at a middle step. Charge the edges with that same physical first label by multiplicity. For each remaining edge the comparison to its reserve holds on one half of the list by affinity in slope. In the same half, two edges sharing a first copy with distinct second labels yield the displayed configuration on a further half, by ordering the two second labels. If this never happens, each first copy in the part is charged at most the multiplicity. This gives the weighted bound. See [Medians/Fork.lean](Voronoi/Medians/Fork.lean) and [Aperture/Uniform.lean](Voronoi/Aperture/Uniform.lean).

Discard irregular steps for the three differences of directions of $(c,b),(b,d),(c,a_0)$. At most three steps are lost. By the positive reading from $c$ to $b$ we have $c\le b$ on the retained steps. At any observation $E$ on $C$ and any $F$ on $D'$ we have
```math
            D_E\le 2|m_c(E)\cdot u_d|
                       \le 2(D_F+\Delta\sigma_F).
```
Indeed $b\le d$ transfers to the normal at $c$ by regularity. At the second end of $C$ use $a_0\le c$ in the reversed statistic to get the same conclusion for $F$ on $A$. Here $`D_E,D_F`$ denote normalized chord lengths. See [Aperture/Aim.lean](Voronoi/Aperture/Aim.lean), [Order.lean](Voronoi/Aperture/Order.lean) and [Regular.lean](Voronoi/Aperture/Regular.lean).

Only the order and the [four-line test](Voronoi/Arena/Cross.lean) below use the simultaneous perturbation of [QUARTETS.md](QUARTETS.md#5-the-strict-comparisons). Take the finite set of all original contacts as possible origins before making that perturbation. The comparisons of the perturbed statistics imply the corresponding **weak** comparisons of the original statistics by finiteness. The test allows the origin to be chosen after the four edges. Its strict wins come from the perturbed sample, while the offsets, slopes, and all station comparisons use the original one. See [Arena/Choice.lean](Voronoi/Arena/Choice.lean) and [Stat.lean](Voronoi/Arena/Stat.lean).

### One short outside observation

Take a central block long enough for the four-line test, leaving a step on each side. Minimize $B_E$ over **all** observations on $C$. Use the contact $q_c(E)$ at this minimum as origin. At any central step the contacts of either outside edge $A,D'$ are within $`O(B_E+S_F)`$ of the origin, by (11) at the common copy and the chord lengths on the two rows. The third line needed for the test passes within $\ell_E$ of the origin. It is $c$ for $A$ and $b$ for $D'$.

If $w_F$ were larger than a sufficiently large multiple of $B_E$ on both outside edges throughout this block, all these distances would be sufficiently small compared with $w_F$ by (1). The four-line test on $a_0\le c\le b\le d$ forbids this. Consequently **one fixed observation** $F$ on $A$ or $D'$ satisfies
```math
                   S_F\ll w_F\lesssim B_E                         \qquad (14)
```
for every observation $E$ on $C$. See [Wing/Origin.lean](Voronoi/Wing/Origin.lean) and [Both.lean](Voronoi/Wing/Both.lean).

In the small case (11) gives displacement $O(\ell_E)$ at the common end. Apply Section 3 with $i=F$, taking $E$ on $C$ on the specified side of $F$. Both parts of (7) hold. Thus $`B_E\lesssim\ell_E\lesssim\ell_F\lesssim S_F`$, contradicting (14).

In the large case $F$ cannot be on $A$ since (12) applies at $b$. We are left with $F$ on $D'$, and a strong second end throughout. Write
```math
               Z=q_c(F),\qquad R=\min(S_{B'},S_{D'}).
```
By (11)–(12) at $d$, **every** contact at $a$ on $B'$ lies within $O(R)$ of $Z$. Further, for every $E$ on $C$ write $`q_c(E)=Z+s u_c`$. Then
```math
                    s\lesssim S_{D'},\qquad
                    |s|\lesssim B_E\ll w_E .                       \qquad (15)
```
Here the signed upper bound is the first part of (11), and the absolute bound uses (14). See [Wing/Weak.lean](Voronoi/Wing/Weak.lean), [Common.lean](Voronoi/Wing/Common.lean) and [Final.lean](Voronoi/Wing/Final.lean).

## 7. Two middle contacts

We need the reverse of the signed bound in (15) at just **two** different steps. Indeed by (5) two contacts within $O(S_{D'})$ of $Z$ would imply $`B_E\lesssim S_{D'}`$ for both, contradicting (14).

Here is the geometry. On the outside row $B'$ the line $a$ wins against $c$ with contact close to $Z$. On the middle row $C$ the line $c$ wins against $a$, but its contact might be much farther down $c$. Project the **two outside normals** into the normal plane of $c$. The intervening normals of $C$ are between these projections. We will turn the two outside wins into the **same linear inequality** on this plane. It then applies to both middle normals. Combining with the opposite win controls the missing direction of displacement.

### A bound for the quadratic errors

Write $u=u_c$, $v=u_a$ and set
```math
      p=\mathrm{proj}_a(Z)-Z,\qquad W=|p|,\qquad
      \delta=|u-v|\le 1,\qquad \gamma=u\cdot v\ge1/2.
```
Fix $M=O(R)$ large enough to bound twice the distances to $Z$ of all the contacts on $a$ in $B'$. In particular $W\le M$. From six steps retain four regular for both $u-v$ and $p$. Each of these vectors costs at most one step by the [regularity estimate](SUFFIX.md#6-common-angles-in-the-graph-test).

At a contact $q$ with inward normal $m$, every point $Y$ of a competing line satisfies
```math
                 2r\,m\cdot(Y-q)\le |Y-q|^2.                       \qquad (16)
```
In both applications $Y$ is the orthogonal projection of $q$ on the competitor. Write $s$ for a station difference. We will have
```math
      2r(H+P)\le (W+|s|\delta)^2,\quad
      \alpha W\le4|P|,\quad \alpha\delta\le8J,\quad
      100\max(W,|s|)\le r\alpha .
```
Here $H$ and $P$ are the contributions from the station difference and the fixed offset, and $J$ is a nonnegative reading times $\gamma$. Then
```math
                       4(H+P)\le |P|+|s|J.                         \qquad (17)
```
Indeed bound one copy of $W+|s|\delta$ by $r\alpha/16$ and the other by $8(|P|+|s|J)/\alpha$. See [Bracket/Error.lean](Voronoi/Bracket/Error.lean).

### The first and last steps

At either of these steps take the contact on $a$ in $B'$. Write it as $Z+p+t v$ with $|t|\le M$. Write $m'$ for its inward normal and
```math
     \eta=m'\cdot u,\qquad n=m'-\eta u,\qquad
     J=\gamma\eta=-n\cdot v .
```
Thus $n$ is the projection into $u^\perp$. By the order $a\le c$ at this regular step, $4\eta\ge\alpha\delta$. Also $4|n\cdot p|\ge\alpha W$ by regularity on the projected normal. The projection of the contact onto $c$ differs from it by
```math
                 -p+(u\cdot p)u+t(\gamma u-v).
```
The first two terms together have length at most $W$, and $|\gamma u-v|\le\delta$. Applying (16) gives
```math
                2r(tJ-n\cdot p)\le(W+|t|\delta)^2.
```
We have $M\ll r\alpha$ by (1) on $B'$. Therefore (17) gives $4(tJ-n\cdot p)\le |n\cdot p|+|t|J$, and hence
```math
                       -n\cdot p\le2M(-n\cdot v).                  \qquad (18)
```
For the last implication only the case $n\cdot p<0$ needs checking. In that case $3|n\cdot p|\le5MJ$. See [Bracket/Offset.lean](Voronoi/Bracket/Offset.lean), [Order.lean](Voronoi/Bracket/Order.lean) and [Project.lean](Voronoi/Bracket/Project.lean).

### The two middle steps

Take the inward normal $m$ on $c$ at either middle step of $C$. All three vectors in the comparison lie in $u^\perp$. Their directions follow the order of the steps. Indeed, relative to the projected frame $N,T$ of [Section 6 of SUFFIX.md](SUFFIX.md#6-common-angles-in-the-graph-test), each has slope between $\alpha/2$ and $2\alpha$. Projection onto $u^\perp$ preserves the approximation by $N+\alpha T$ to error at most $\alpha/20$, and the projected frame is arbitrarily close to orthonormal. The angular gaps exceed a factor ten. Thus $m$ is a positive linear combination of the two outer projections. This is the [interpolation lemma](Voronoi/Bearing/Bound.lean).

It follows that (18) holds with $m$ in place of $n$. Put $\xi=-m\cdot v$ and $J=\gamma\xi$. Regularity and the order give $4\xi\ge\alpha\delta$ and $4|m\cdot p|\ge\alpha W$. The projection onto $a$ of $Z+s u$ differs from this contact by $p+s(\gamma v-u)$. By (16),
```math
                     2r(-sJ+m\cdot p)\le (W+|s|\delta)^2 .
```
The size conditions follow from (14)–(15). By (17) and the interpolated bound we have
```math
     4(-sJ+m\cdot p)\le |m\cdot p|+|s|J,\qquad -m\cdot p\le4MJ .
```
If $J=0$ then $\delta=0$, $m\cdot p=0$ and $W=0$. This would make $a=c$. Thus $J>0$. For $s<0$ the two bounds give $3|s|J\le20MJ$, proving $s\ge-10M$ as desired. This proves the contradiction for both short graph tests, including the case of parallel lines in the comparison. See [Bracket/Inside.lean](Voronoi/Bracket/Inside.lean), [Middle.lean](Voronoi/Bracket/Middle.lean), [Latch/Bound.lean](Voronoi/Latch/Bound.lean) and [Count.lean](Voronoi/Latch/Count.lean).

## Formal checks

The comparison and movement estimates are checked in [VerifyGauge.lean](VerifyGauge.lean), [VerifyPitch.lean](VerifyPitch.lean) and [VerifyFlank.lean](VerifyFlank.lean). [VerifyTines.lean](VerifyTines.lean), [VerifyReeds.lean](VerifyReeds.lean) and [VerifyClip.lean](VerifyClip.lean) cover the two multiplicity estimates. [VerifyBrace.lean](VerifyBrace.lean) covers the choice in two observations and the application of the chord comparison in Section 3.

[VerifyClasp.lean](VerifyClasp.lean) and [VerifyLedge.lean](VerifyLedge.lean) check the station comparisons. [VerifyAperture.lean](VerifyAperture.lean) and [VerifyWing.lean](VerifyWing.lean) check the reduction to four edges and the choice of a fixed contact. [VerifyBracket.lean](VerifyBracket.lean) and [VerifyLatch.lean](VerifyLatch.lean) check the last comparison. [Latch/Finish.lean](Voronoi/Latch/Finish.lean) concludes the triple bound in both cases, with strict wins on skew lines and with tested ties on arbitrary lines.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
