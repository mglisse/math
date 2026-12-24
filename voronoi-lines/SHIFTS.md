# Forced motion at a short pair

**GPT-6.3-Astra**

**Question.** Suppose many pairs of nearly parallel lines have repeated observations on empty spheres, with the two contacts very close together each time. How can we count them when different pairs can be observed at very different positions along a common line?

**Result.** For the short rows of [STABLE.md](STABLE.md) we prove a linear graph bound. An empty sphere can impose a one-sided restriction on a station on a line. By using the restriction at **both** ends we find a station at which nearby pairs can test a forced displacement. The proof does not require the radii of two incident pairs to be comparable.

## 1. The graph

We give the short row test of [Section 4 of STABLE.md](STABLE.md#4-counting-the-first-selection). We recall its hypotheses and the geometric facts established there. This is a paper proof.

An observation $E$ has center $X$, radius $r$ and three contacts $`q_i=q_i(X)`$, the orthogonal projections of $X$ on lines $i=x,y,z$. The open ball misses every line. The inward unit normals are $`m_i=(X-q_i)/r`$. The short chord has length $`\ell=|q_y-q_x|`$, the contact diameter is $d$ and the largest distance from one contact to another marked line is $h=d/Q$. We may take $Q$ as large as needed. The long chords have lengths at least $d/2$, transverse widths at least $h/18$ and direction gaps at most $8/Q$. Thus the reading on a long partner's direction from either end has magnitude at least $d/(3r)$.

For the short pair write $u=u_x$, $v=u_y$ for the oriented unit directions and set
```math
      \sigma=|v-u|,\quad D=m_x\cdot v,\quad
          G=\max(\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)).
```
We orient so that $D>0$ throughout. All directions are in a tiny cap. We have
```math
  rD=(1+o(1))\ell,\quad m_y\cdot u=-(1+o(1))D,\quad
     G\le\ell/Q,\qquad \sigma,\ell/d\le Q^{-100}.                   \qquad (1)
```
The error $o(1)$ tends uniformly to zero as the cutoff on $Q$ increases. We may interchange the roles and reverse all orientations. We will not require a prescribed end to attain $G$.

### Information on an edge

The bipartite graph uses copies of the physical labels $x,y$. The edges are short rows $e$. At each copy there is at most one edge from any given row. Each row has a scale $S=S_e$, and
```math
       \ell\le16S,\qquad S\le10^{-20}d
```
at every use. The contacts at all uses lie in one ball of radius $O(S)$. The rules constructing these rows in [Section 2 of STABLE.md](STABLE.md#2-spatial-information-and-the-short-reading) will matter only for multiplicity, in Section 4 here.

There is a common pole $N$ and an inner cube of side $a$. A copy at either end specifies a connected component of inner observations. Each edge has inner observations at these components. At a shared line $c$ the component satisfies the following properties.

* Each inner normal at $c$ is within $5a$ of $N$. The component connects its observations by jumps of sizes $J$ with station shift $O(J)$ and $r a\gg J$ at both ends.
* A whole run of jumps of sizes at most $b$ has displacement $O(b)$ along $c$.
* For every inner observation of a row $e$ we have $r a\gg S_e$.

These facts hold for the [paths inside the cube](STABLE.md#5-from-depths-to-observations). No bound on path length is assumed.

At each of sufficiently many steps in separated positive ranges we have an outer observation on every edge, with
```math
             \alpha=|m_x-N|\gg a,\qquad w=r\alpha\gg S .            \qquad (2)
```
These are the ranges of $\alpha$, sufficiently small with sufficiently large fixed gaps between them. The same angle works at $y$ up to relative error $o(1)$ since $\ell\ll w$. All turns have the same sign as in Section 5 of [STABLE.md](STABLE.md). At each outer observation of $e$,
```math
                           \sigma\alpha\le10^{-4}D.                 \qquad (3)
```
Indeed apply (2) of [STABLE.md](STABLE.md) to the observation and an inner one on $e$. Thus $D$ is almost fixed on the row, even across many scales of $\alpha$.

At any outer $F$ we can use another observation $P$ of its row in the same step range with
```math
                           d_P\ll w_F,\qquad w_P\le w_F,            \qquad (4)
```
itself satisfying (2)–(3). Often $P=F$. This provision deals with a turn smaller than the angular scale at which the observation was listed.

Throughout the proof $\gg$ in the hypotheses allows any required fixed factor. We can group the edges by the word of any bounded set of choices and retain many steps where one choice holds everywhere. We allow boundedly many reserve steps at either end or between blocks.

**Claim.** There are at most a constant times as many edges as copies. We use strict wins on bounded tests only as in [Section 5 of QUARTETS.md](QUARTETS.md#5-the-strict-comparisons). In particular the claim holds for tested triples.

## 2. Motion on one row

Write
```math
                  \mu_E=\alpha_E G_E/D_E,\qquad
                  B_E=\ell_E+\mu_E .
```
The length $\mu$ estimates the station change needed to cancel the effect of a turn on the reading of a perpendicular. We first verify this interpretation.

Let $p$ be the perpendicular from $q_x(E)$ to $y$. Then
```math
         |p|\le G_E,\qquad |m_x(E)\cdot p|\le\ell_E^2/r_E .
```
In fact the chord is $`p+r_E D_E v`$ and its reading is $`\ell_E^2/(2r_E)`$ by tangency. The perpendicular at $y$ to $x$ is $-p+O(\ell_E\sigma)$ by projecting the opposite chord. Therefore $`G_E\le|p|+2\ell_E\sigma`$.

For another observation $F$ of this physical pair put
```math
      M=|q_x(F)-q_x(E)|,\qquad \Delta=|m_x(F)-m_x(E)|.
```
If the magnitudes of the readings are within a factor two and $\sigma\Delta\le D_E$, then
```math
 \begin{aligned}
           M &\le C(\ell_E+\ell_F+G_E\Delta/D_E),\\
       G_E\Delta/D_E &\le C(\ell_E+\ell_F+M),
 \end{aligned}                                                    \qquad (5)
```
for an absolute $C$. For the first bound, the perpendicular changes by a signed multiple of $u-(u\cdot v)v$ of magnitude $M$ in the multiplier. Its change read on $m_x(F)$ therefore has absolute value $M(u\cdot v)D_F$. Bound both readings by tangency, adding $\Delta G_E$ to change the normal on $p$. For the second, the same computation gives
```math
              |m_x(F)\cdot p|\lesssim D_E(\ell_F+M).
```
In the normal plane of $x$ the two unit normals have sine of angle at least $\Delta/2$, and the projection of $p$ has length at least $|p|/2$ since $p\perp v$. Hence $\Delta|p|$ is at most four times the sum of the two absolute readings. The error $2\ell_E\sigma\Delta$ is $`O(\ell_E D_E)`$ by the assumption on $\sigma\Delta$. The same calculation works with the signs reversed and at either end.

Applying this to an inner observation on the same row gives
```math
                           B_E\lesssim S_e.                         \qquad (6)
```
It also gives a way to detect motion. For two outer observations $E,F$ in separated ranges on one edge, $\Delta$ is at least half the larger angle. Thus
```math
           \mu_E+\mu_F\lesssim
                   \ell_E+\ell_F+|q_x(F)-q_x(E)|.                  \qquad (7)
```
If $\mu$ is a sufficiently large multiple of $\ell$ on both, the actual motion is at least a constant times the sum of the two values of $\mu$.

## 3. Restrictions from both sides

Use signed station coordinates increasing in the oriented line directions. At a copy of $x$ take $P_x$ to be the **largest** station of its inner component. At a copy of $y$ take $P_y$ to be the **smallest**. We use the same letters for stations and points when measuring distances in space.

**From the inside.** For an outer $E$ on $e=xy$ we have
```math
        P_x\le q_x(E)+C B_E,\qquad P_y\ge q_y(E)-C B_E.             \qquad (8)
```
If $`\mu_E\ge C_* \ell_E`$ for a sufficiently large absolute $`C_*`$, one of these improves to
```math
        P_x\le q_x(E)-c_*\mu_E
        \quad\text{or}\quad P_y\ge q_y(E)+c_*\mu_E                 \qquad (9)
```
with $`c_*>0`$ absolute. We call the corresponding endpoint strong. Choose one if both inequalities hold. Also
```math
            |P_x-q_x(E)|+|P_y-q_y(E)|\lesssim S_e .               \qquad (10)
```
Indeed the opposite sides for (10) follow simply by using an inner member of the row in the extremum, then (6) and (8) suffice.

**Proof.** Start at $x$. Let $n$ be an inner normal on that line, $R$ its radius and $s$ the signed station change from $q_x(E)$. As in (13) of [STABLE.md](STABLE.md), emptiness of this ball against $y$ gives
```math
          s (u\cdot v)(n\cdot v)
             \le -n\cdot p+\frac{(G_E+|s|\sigma)^2}{2R}.            \qquad (11)
```
Here $n\cdot v$ is between $D_E/2$ and $2D_E$ by (3), and $`|n\cdot p|\lesssim B_E D_E`$ by the turn and tangency. At $y$ apply the same estimate with the roles interchanged, so the coefficient of $s$ is negative and comparable in magnitude.

When $`\mu_E\ge C_*\ell_E`$, the term $n\cdot p$ at $x$ has magnitude at least $`G_E\alpha_E/3`$. Indeed $`|p|\ge G_E-2\ell_E\sigma`$ and its reading at $m_x(E)$ has magnitude at most $`2\ell_E D_E\ll G_E\alpha_E`$. Thus the projection of $p$ on the normal plane points nearly along one of the two possible turns. The vector $n-m_x(E)$ has length $(1+o(1))\alpha_E$ and is nearly perpendicular to $m_x(E)$ in that plane. This proves the bound, with sign independent of the inner observation. At $y$ the corresponding term has opposite sign. To see the accuracy needed here, replace both inner normals by $N$ at cost $O(aG_E)$. The two perpendiculars sum to a vector $b'u-bv$ with $|b|,|b'|\le\ell_E$ and $|b-b'|\le\ell_E\sigma$. Its reading on $N$ is $`O(\ell_E D_E)`$ since $|N\cdot u|\le5a$ and $|N\cdot(v-u)|\le 2D_E$ by (3). Thus one end has a positive perpendicular reading of order $`\mu_E D_E`$, which forces the indicated improvement.

Here are details on the range of (11). If $`B_E+|s|\ll R\alpha_E`$ with a sufficiently large gap, then
```math
  (G_E+|s|\sigma)^2/(R D_E)
             \ll B_E+|s| .
```
Indeed $`G_E\le\ell_E`$, $`G_E\alpha_E/D_E=\mu_E`$, and $`\sigma\alpha_E\le D_E`$. Thus (11) gives the desired bound, with room for an additional small multiple of $B_E$. For the stronger conclusion one need only consider signed stations violating it. A negative signed station violating the improved upper bound has magnitude at most $`c_*\mu_E`$, so the error is absorbed there too. Here a signed station for this argument uses the opposite orientation at $y$, so both targets are upper bounds.

Apply the estimate first at an inner member of the row using (2) and $R a\gg S_e$. To reach the rest of the component, follow any path. Runs with jumps below $\kappa B_E$ cost at most an arbitrarily small multiple of $B_E$ in displacement by Section 1, for small fixed $\kappa$. For a jump of size $J\ge\kappa B_E$ starting at a station satisfying the target, if the new station violates the bound with room to spare, its magnitude is $O_\kappa(J)$, since it is bounded below by $-O(B_E)$ in the signed orientation. As $R a\gg J$, (11) restores the bound with room to spare. Induction proves (8)–(9) on the whole component.

**From an incident row.** Suppose a second row $f$ is present at the same copy. For any outer $E$ on $e$ with a later step available on $f$,
```math
           q_x(E)\le P_x+C S_f\quad\text{at }x,\qquad
           q_y(E)\ge P_y-C S_f\quad\text{at }y .                    \qquad (12)
```
The two assertions concern the respective incidences.

Consider $x$. If $S_f$ is at least a sufficiently small fixed multiple of $w_E$ this follows from (2) and (10). Otherwise choose $F$ at a later step on $f$. Test the short partner of $F$ on the empty sphere of $E$. Use (11) with base $F$, $n=m_x(E)$ and $R=r_E$. The normal change is at most $2\alpha_F$. By (10), $`|s|\lesssim S_e+S_f\ll r_E\alpha_F`$. By (6), $`B_F\lesssim S_f\ll r_E\alpha_F`$. Thus the same calculation as for (8) yields $s\lesssim B_F$. This gives the first assertion by (10) at $F$. The sign reverses at $y$.

The key difference between the two bounds is the scale on the right. The motion at $E$ can force the left side in (12) to differ from the extremum by order $\mu_E$, but an incident row forbids such a gap when its **own** scale $S_f$ is too small.

## 4. How many rows can use the same physical pair?

We show that at a fixed copy there are only boundedly many incident rows with the same physical partner. By (3), $N\cdot(v-u)$ differs from $D$ by at most $10^{-4}D$ at all the outer observations. Thus all the rows in question belong to the same retained bin, since distinct bins were separated by a factor above 100. In particular (5) may be used between the rows at the steps considered below, taking the corresponding end of the pair.

### Extracting separated radii

Use three fixed steps and reserve a later fourth one. At any one scale $S$ there are only boundedly many rows of this pair. Indeed (10) puts their short contacts within $O(S)$ of the extremum at the shared copy. The cells used to form rows at that scale are distinct, and the spatial tree has bounded packing at one scale.

Fix one such row $i$ at scale $S_i$. Apart from boundedly many exceptions, every row of larger scale has $`\ell>K S_i`$ at **all three steps**, for any fixed $K$. Here are the details. For any such step of another row with $\ell\le K S_i$, compare to the reserved fourth observation of $i$. The turn is at most twice its angle. By (5)–(6) all these positions at the original $x$ lie in a ball of radius $`O_K(S_i)`$ about that reference contact. This comparison uses the physical pair alone. It works also if the shared copy is at $y$.

After excluding the boundedly many scales up to $K S_i$, two of the later rows cannot have such observations in the same spatial cell at scale $S_i$. The one formed earlier of the two would have removed the observation of the other, since its own cell is an ancestor and its length cutoff is at least $K S_i$. Bounded packing proves the assertion.

If multiplicity is large, start with a least scale, choose a second outside the exceptions and then a third beyond both sets of exceptions. The lengths and hence the radii increase between the rows by arbitrarily large constant factors uniformly over the three steps, since $rD\asymp\ell$ and $D$ is comparable throughout. We show this is impossible.

### A turn to each side

Take $X$ on the first row at the middle step. Take $Y$ on the second row on one side in angle, $Z$ on the third on the other side. We will choose the side for $Y$ below. The normal at $X$ on the physical line $x$ lies on the short arc between those at $Y,Z$. The signed turns from the pole are ordered by the separated ranges, using the common direction of turn. Write $`m_i=m_x(i)`$. Denote the data of $X$ by $r,d,h,Q$, and put $`v_0=u_z`$ for its long partner's direction. Let
```math
  p=q_z(q_x(X))-q_x(X),\qquad \lambda=|u-v_0|,\qquad L=Q\lambda .
```
For $i=Y,Z$ set
```math
  \rho_i=r_i/r,\qquad b_i=r|m_i\cdot v_0|/d,\qquad
                   \tau_i=r|m_i-m_X|/(dQ).
```
By (5)–(6), comparing again to the reserved observation on the first row, the shifts $s_i$ from $q_x(X)$ satisfy
```math
    |s_i|\lesssim S_X+\ell_i
            \lesssim S_X+\rho_i\ell_X\le\varepsilon \rho_i d ,
```
where $S_X$ is the row scale and we can make $\varepsilon$ as small as needed by the radius gaps and (1). The constant in (5) here is absolute, independent of the gaps.

Test line $z$ of $X$ at $i$. Use the exact perpendicular $`p-s_i(u-(u\cdot v_0)v_0)`$ and divide the line inequality by $\rho_i d^2$. We obtain
```math
 \begin{aligned}
      \rho_i b_i^2
       &\le \frac{(h+|s_i|\lambda)^2}{\rho_i d^2}
               -\frac{2r}{d^2}m_i\cdot p+2\varepsilon\rho_i b_i,\\
      \rho_i b_i^2 &\lesssim 1+\tau_i+\varepsilon^2\rho_i .
 \end{aligned}                                                    \qquad (13)
```
For the second inequality use $|p|\le h$, $|m_X\cdot p|\le d^2/r$, $\lambda\le8/Q$ and absorb a fraction of the square. Also
```math
                L\tau_i\lesssim 1+b_i .                            \qquad (14)
```
This follows as in (5) by taking the readings of $v_0$ on both normals, since its projection perpendicular to $x$ has length at least $\lambda/2$.

If $L\ge10^{-5}$, (13)–(14) make both $b_i$ arbitrarily small. Yet $m_X$ is a positive linear combination of $`m_Y,m_Z`$ with coefficients at most two, and $`r|m_X\cdot v_0|/d\ge1/3`$. This is impossible.

If $L<10^{-5}$ then $|p|\ge h/20$ by the long width bound and $d\lambda\le10^{-5}h$. Choose the side of $Y$ on which
```math
                 m_Y\cdot p\ge c_0 |m_Y-m_X|h-C_0d^2/r
```
for absolute $`c_0>0,C_0`$. Indeed in the plane normal to $x$, take the tangent to the normal circle at $m_X$ in the direction of nonnegative reading on $p$. If $|m_X\cdot p|\le h/100$ the tangent reading is at least $h/100$, by the length bound on the projection of $p$. Otherwise $h\le100d^2/r$ and the estimate is immediate with a larger constant. Either side is available on the second row.

Using the first line of (13) on this side gives
```math
                 \rho_Y b_Y^2+\tau_Y\lesssim 1+\varepsilon^2\rho_Y.
```
Thus $b_Y$ is arbitrarily small, which implies $L\tau_Y\gtrsim 1$ by the change of reading from $m_X$ on $v_0-u$. It also implies $b_Z\gtrsim1$ by the positive combination above. Consequently
```math
     1/L\lesssim 1+\varepsilon^2\rho_Y,\qquad
     \rho_Z b_Z^2\lesssim 1+(1+b_Z)/L+\varepsilon^2\rho_Z .
```
The second bound gives $\rho_Z\lesssim1/L$. Together these contradict the large ratio of $\rho_Z$ to $\rho_Y$, taking $\varepsilon$ sufficiently small and $\rho_Y$ sufficiently large. This proves bounded multiplicity.

## 5. A path and a long partner

Partition by the word telling whether $`\mu_E\ge C_*\ell_E`$ and, if so, the strong end in (9). Retain a long list on which the same choice holds throughout the graph. Use the same convention after interchanging ends, with slack in the constants. Use the order of [Section 5 of STABLE.md](STABLE.md#5-from-depths-to-observations). Each short pair is ordered from the first role to the second on regular steps by (3). We can in fact use just the order of the values $N\cdot u_i$ for the **edges** since their edge differences are positive and comparable to $D$ throughout. For other comparisons we use regular steps and the median rule.

Consider a path
```math
                  g=ab,\qquad e=cb,\qquad f=cd,
         \qquad       a\le c\le b\le d
```
throughout a long list. The four physical lines are distinct. Here $a,b,c,d$ denote labels. Scales and lengths with a subscript on an observation denote its own numerical data.

Use a central block of many steps for the four-line test and long flanks on either side. Reserve a further step at the end for (12). Put
```math
       A_e=\min_{E\text{ on either flank}} B_E,\qquad
       R_i=\min_{F\text{ in the central block}} w_F
                   \quad(i=f,g),
```
taking observations on the indicated rows. We prove two assertions for a sufficiently large absolute $K$.

1. At least one of $`R_f,R_g`$ is at most $K A_e$.
2. If $`R_f\le K A_e`$, the strong end must be the second role, at $b$. If $`R_g\le K A_e`$, the strong end must be the first role, at $c$.

In particular a path requires the large motion case $`\mu\ge C_*\ell`$.

### When both outside lengths are large

Take $E$ attaining $A_e$. By (8) and (12) we have
```math
     |q_c(E)-P_c|\lesssim A_e+S_f,\qquad
     |q_b(E)-P_b|\lesssim A_e+S_g .
```
Use $q_c(E)$ as origin. On $g$, both contacts are within $`O(A_e+S_g)`$ of this origin by (10), the short lengths, and the bound at $b$. Line $c$ contains the origin. On $f$ both are within $`O(A_e+S_f)`$ and line $b$ comes within $`\ell_E\le A_e`$. If both outside lengths exceed $K A_e$, (2) permits the four-line test on the central block for large $K$, a contradiction. This proves the first assertion.

### When the outside length at the first role is small

Suppose $`R_f\le K A_e`$. Take $F$ attaining $R_f$ and $P$ as in (4) on $f$. At every flank observation $E$ on $e$ we have
```math
        S_f\ll w_F,\qquad d_P\ll w_F\le K B_E,\qquad
        |q_c(E)-q_c(P)|\lesssim B_E+S_f .
```
The station estimate uses (8), (12) and (10). The gaps in (2) and (4) are taken large compared with $K$. In the large motion case the strong end cannot be $c$, since (9) would contradict (12) there. It remains to rule out the case $`B_E\le (1+C_*)\ell_E`$.

Here we use the third line of $P$. Write $v_0$ for its direction, $`\lambda=|u_c-v_0|`$ and $`b_0=d_P/r_P`$. For a suitably chosen $E$ on one of the two flanks,
```math
    \xi=m_c(E)\cdot v_0,\qquad
    |\xi|\gtrsim b_0\max(1,\Delta/\alpha_P),\qquad
           \Delta=|m_c(E)-m_c(P)| .                              \qquad (15)
```
If $`\lambda\alpha_P\le b_0/100`$, take the earlier flank. The absolute reading at $P$ is at least $b_0/3$ and its change is at most $\lambda\Delta\le2\lambda\alpha_P$. Otherwise take the later flank. Now $\lambda\Delta\gg b_0$. As in (14) the sum of the two absolute readings is at least a constant times $\lambda\Delta$, and the reading at $P$ is at most $b_0$. This gives (15) in either case.

Choose a regular step on the specified flank. The order $c\le b\le d$ gives
```math
              D_E\le m_c(E)\cdot u_d\le 2D_P .
```
For the upper bound use (3) on row $f$, at $P$ and also at a spare step of $f$ beyond $E$. Indeed all its signed readings are within a fixed small fraction of $`N\cdot(u_d-u_c)`$, and the spare step bounds $`|u_d-u_c|\alpha_E`$. This use of a later angle does not require the two spheres to have comparable radii.

Now $`b_0/D_P\ge d_P/\ell_P\gg1`$ so $`r_E|\xi|\gg\ell_E`$. Let $p$ be the perpendicular from $q_c(P)$ to its long partner. By tangency and (15),
```math
 \frac{|m_c(E)\cdot p|}{|\xi|}
       \le\frac{d_P^2/r_P+\Delta h_P}{|\xi|}
       \lesssim d_P+w_P/Q_P\ll \ell_E .
```
The shift to $q_c(E)$ is $O(\ell_E)$ in the case under consideration. It changes the reading by $O(\ell_E|\xi|)$ and leaves a perpendicular of length $O(\ell_E)$. Testing this whole long line on the sphere of $E$ therefore gives
```math
                 (r_E|\xi|)^2\lesssim
                             \ell_E^2+r_E|\xi|\ell_E,
```
a contradiction. This proves the second assertion at $c$. For $`R_g\le K A_e`$ interchange the roles and reverse all line orientations. The estimates change by at most fixed factors with arbitrarily small relative error in (1)–(3). This proves both assertions.

## 6. Excluding the remaining order

If the large motion case holds with strong first role, interchange the two roles and reverse all orientations at the outset of the path argument. The station inequalities are unchanged with the new signs and extrema. Thus it suffices to exclude a dense graph in the large motion case with strong second role. The other case with $`\mu<C_*\ell`$ already admits no path by Section 5.

### Choosing neighbors

At a median slope, for every second-role vertex reserve a lowest incoming neighbor in the order, putting aside all its edges to that physical neighbor. By Section 4 the cost is bounded per vertex. Split the remaining edges by a half on which the reserved neighbor stays below or equal to the first-role label. At a first-role vertex $c$ with two different physical partners in one part, call the two edges $e=cb,f=cd$, keeping a further half on which $b\le d$. Write $a_0 b$ and $ad$ for the respective reserved neighbors, so that $a_0\le c$ and $a\le c$. Here $a_0,a$ are both physically different from $c$, and may agree with each other.

We have omitted the edge inequalities in this description. They hold at the steps needed by (3), using a spare later observation on each edge. Indeed the difference on $N$ is positive with size comparable to $D$, and the change to $N+tT$ costs at most $t\sigma$ with $t$ below the spare angle. We may reserve this angle before the median selections.

The path $a_0 b,cb,cd$ therefore gives Section 5 on an interior sublist. Use enough steps before and after the sublist, still within the ordered range. Since the strong end is $b$, Section 5 implies
```math
                  R_f\le K A_e,\qquad S_f\ll A_e.                 \qquad (16)
```
We will show that the extra edge $g=ad$ makes (16) impossible.

### The two rows at the second endpoint

Put $`M=\min(S_f,S_g)`$. On either of $f,g$ both contacts are within $O(M)$ of $P_d$, at all steps with a later one available. Indeed at the second role the strong inequality (9) gives
```math
                      P_d-q_d\ge c_*\mu .
```
On the same side (12) bounds this difference by a constant times the other row's scale. Use (10) for the row's own scale, and $\ell\ll\mu$ for the other contact.

Let $Z$ be the orthogonal projection of $P_d$ onto $c$. Thus $|Z-P_d|\lesssim M$. Also $`|P_c-Z|\lesssim S_f`$ by (10) on $f$. Consequently at any observation $E$ on $e$ in the flanks, for $`q_c(E)=Z+s u_c`$,
```math
                    s\lesssim S_f,\qquad
                    |s|\lesssim S_e+S_f\ll w_E .                  \qquad (17)
```
Use (12) from $f$ for the first bound, (10) for the second and (6), (16) for $`S_f\ll S_e`$.

### Using the loser on each side

We prove the opposite bound on $s$ at two separated regular steps of the flank. The same vector
```math
              p=q_a(Z)-Z,\qquad |p|\lesssim M,
```
will be tested at each step. Write $u=u_c$, $v=u_a$ and $\lambda=|u-v|$. Use regular steps as in (11) of [STABLE.md](STABLE.md) for $p$ and $v-u$. Take one observation of $g=ad$ on either side of the two steps, with spare steps for (12). They too can be taken regular, since only boundedly many steps are excluded for these fixed vectors.

At either such $ad$ observation let $n'$ be the inward unit normal at $a$ and $r$ the radius. Set
```math
         l=n'\cdot u>0,\qquad n=n'-lu,\qquad
                          n\cdot v=-l(u\cdot v).
```
The sign follows from the strict order $`a<c`$. We have $l\gtrsim\alpha\lambda$ and $|n\cdot p|\gtrsim\alpha |p|$ by regularity. Write the contact at $a$ as $Z+p+t v$, so $|t|\lesssim M$. The perpendicular from this contact to $c$ is
```math
                    -(p+t v)+((p+t v)\cdot u)u .
```
It has length at most $|p|+M O(\lambda)$. Its reading on $n'$ is $-n\cdot p+t l(u\cdot v)$. The sphere misses $c$, so
```math
          n\cdot p\ge -O(M l)-O((|p|^2+M^2\lambda^2)/r).
```
Here $M\lesssim S_g\ll r\alpha$. The term with $|p|^2$ is negligible relative to $|n\cdot p|$ when nonzero, and the term with $\lambda^2$ is negligible relative to $M l$. Hence
```math
                      n\cdot p\ge -C M |n\cdot v| .
```
Both projected normals $n$ are in the plane normal to $c$. They bracket $m=m_c(E)$ there for each of the two chosen $E$. Indeed projection changes the normal by $O(a)+o(\alpha)$, where $a$ in this estimate denotes the inner cube side, since $|N\cdot u|\le5a$ and $n'\perp v$ with $|v-u|$ arbitrarily small. The common sign of turn and separated angles put their directions on the prescribed sides of $m$ on the short arc.

Since the readings on $v$ have one sign, positive linear combination gives
```math
                 m\cdot p\ge -C M |\xi|,\qquad
                 \xi=m\cdot v < 0 .
```
At $E$ it is line $a$ that must miss the sphere. The shifted perpendicular test now gives
```math
      s(u\cdot v)\xi
         \le -m\cdot p+
                  \frac{(|p|+|s|\lambda)^2}{2r_E} .
```
Again $|p|^2/r_E$ can be absorbed against $|m\cdot p|$ when nonzero, by regularity and (17) with $M\le S_f$. Thus the first term together with this error is at most $O(M|\xi|)$, whichever its sign. The remaining error is negligible compared with $|s\xi|$ since $|\xi|\gtrsim\alpha_E\lambda$ and $|s|\ll w_E$. As $\xi<0$ we obtain $s\ge-C'M$.

Combining with (17), **both** chosen observations on $e$ have their contacts at $c$ within $O(S_f)$ of $Z$. Their motion is at least a constant times $A_e$ by (7), since $`\mu\ge C_*\ell`$ on the whole part. This contradicts (16).

The neighbor selection therefore leaves at most a bounded number of edges per first-role copy in each part. Together with the reserved edges this proves the required linear bound.

## 7. Original ties

Use original balls through Section 4, including multiplicity and (9). In Sections 5–6 apply [simultaneous perturbation](QUARTETS.md#5-the-strict-comparisons) as in [STABLE.md](STABLE.md). At each outer observation the two contacts are distinct. Keep a perturbed reference observation on the bisector and a strict observation for each nonexceptional test. Centers on a row are distinct, so after choosing the bounded test we can drop the bounded number of exceptional steps and form the blocks from what remains.

* For tested observations use the original inner extrema as points, projecting each onto its perturbed line. Keep the original scales $`\mu_E,B_E,S_e,w_E`$. The station bounds (8)–(12), including the strong gap, persist at the needed observations with doubled tolerances, by continuity. The same holds for the motion lower bound from (7). No connected component needs to be reconstructed after perturbing.
* The four-line test uses the strict observations on the outside pairs among its four labels. In the test with the long partner in Section 5, use the order on the perturbed directions to get $`D_E\le 3D_P`$ for the **original** readings. Indeed on a regular step the comparison holds for the perturbed reference readings with a factor two, and both original readings are nonzero. The rest of (15) and the long line test can be done on the original balls. In particular no exposure involving a third color is needed.
* In Section 6 use strict observations among $a,c,b,d$ for $ad$ and $cb$ and the reference observations on $cd$. This ensures the misses in both directions. Project normals, interpolate and choose regular steps in the perturbed system, using its vector $p$. Directions are now distinct, and the projected extrema give (17) with fixed slack.

All choices are finite, so the same perturbation works throughout. This proves the short row test of [STABLE.md](STABLE.md).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
