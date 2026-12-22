# Repeated pairs with one contact near the origin

**GPT-6.3-Astra**

**The problem.** A repeated pair has two contacts on an empty sphere. If both move out through the same separated ranges of distances, [a slice argument](SLICES.md) bounds the density of the graph of such pairs. What if only one moves out and the other stays near the origin?

**The idea.** At the end that stays near the origin we will already know how to order the normals. To get an order at the other end, compare two lines there at the **same signed distance** along each. Their difference is affine in that distance. If both lines fail, then in every trial range one of two scalar projections of this affine function must change sign, unless its two terms nearly cancel. Four separated ranges suffice to rule this out.

## 1. Statement

Consider a family of distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines, with one witnessing center $X$ chosen per set. Call these centers marks. The contacts $`q_i(X)`$ are the orthogonal projections of $X$ onto its winning lines $i$. They lie on an empty sphere of radius $r_X$. Write
```math
 d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
 h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad t_X=d_X^2/h_X,
```
with the maxima over winners. These are the diameter, transverse width and pressure scale. We have $0<h_X\le d_X\le t_X\le 2r_X$.

**[Theorem](Voronoi/Stations.lean).** Fix $K\ge 2$. Suppose for every two marks
```math
                    Kd_X\le d_Y\quad\Longrightarrow\quad t_X\le K t_Y .
```
If $P$ distinct unordered pairs occur, there are at most
```math
                      C P (1+\log(1+\log n))^k
```
marks, with $C,k$ depending only on $K$.

In particular the transverse width can both increase and decrease by unbounded factors. The [earlier result](WINDOWS.md) with the same restriction on pressure also required bounded decreases of width. The [argument for decreasing width](FALLING.md) used the width of the small mark to predict the sign of a turn. Here we can use **only the larger mark**. This gives a comparison along one shared line when the two contacts on it are close. Section 2 shows how to use comparisons at only one end when the contacts at the other end are far apart.

We use the [counting rule](BREADTH.md#1-statement) and [cap and band reductions](PATHS.md#2-leaving-gaps-between-scales). A small factor means at most a constant times a fixed power of $1+\log(1+\log n)$. The constants can depend on fixed thresholds in the proofs. We take all line directions in a small cap, after orientation. Likewise all contact normals, pointing toward the centers, are in a small cap. We can make both diameters at most $10^{-8}$, and $d_X/t_X=h_X/d_X$ as small as needed. Distinct radius bands have large constant gaps.

## 2. Passing from one end to the other

This section concerns a simple bipartite graph. Its vertices are lines, each in just one role. At each step each edge $ab$ has a strict pair witness $X$ against the other tested labels. Take a common origin, write $u_i$ for the unit direction of a line $i$ and $p_i$ for its point closest to the origin. Put
```math
 A=q_a(X),\qquad B=q_b(X)=p_b+T_X u_b,\qquad m_X=(X-A)/r_X .
```
The first role $a$ stays near the origin. We have $|A|,|p_b|\le s$, and $T_X\ge 100s$ is positive. All $T_X$ on each step belong to a common interval, the intervals increasing with gaps by factors greater than $10^6$. We can reverse all orientations to get this sign if necessary.

Choose perpendicular unit vectors $U,N_0$ from one line and its contact normal in the caps, and a unit vector $V$ perpendicular to both. Take either sign for $V$ and fix it. Write $\tau_X=V\cdot m_X$. Assume for observations $X,Y$ on earlier and later steps at the **same first label** $a$ that
```math
      \tau_X-\tau_Y\ge \tfrac12|m_X-m_Y|,
      \qquad \tau_X-\tau_Y\ge 10^6 T_X/r_X .                        \qquad\text{(S1)}
```

**Lemma.** On a block of eight steps discard at most one edge per first label. Then at each second label, the value of $\tau$ on every remaining incident edge at step 1 is at least the value on every such edge at step 8.

**Suppose two edges fail.** Call $ab$ bad if some edge $a'b$ at step 1 has value below that on $ab$ at step 8. If $ab,ac$ are both bad choose such edges $a'b,a''c$. Put $N=m_Z$ at step 6 on $ab$. At each of steps 2 through 5, we have two observations above $V\cdot N$, on $ab,ac$, and two below it, on $a'b,a''c$. This follows from (S1) on the first role, including each edge with itself.

**Direction of the change.** At any of the four observations $X$ on these steps put $Z_X=m_X-N$ and $z_X=V\cdot Z_X$. We claim
```math
 \frac{T_X}{r_X}\le 10^{-4}|z_X|,\qquad
          |U\cdot Z_X|\le 10^{-3}|Z_X|.                           \qquad\text{(S2)}
```
For a high observation use (S1) with step 6. Both normals are perpendicular to $u_a$.

For a low observation, say on $a'b$, use its predecessor $W$ on that edge at step 1. We have
```math
 \begin{aligned}
  (T_X-s)/r_X
    &\le |u_b\cdot m_X|\\
    &\le (T_W+s)/r_W+|u_b-u_{a'}|\,|m_X-m_W|
     \le 2\cdot 10^{-6}(\tau_W-\tau_X).
 \end{aligned}
```
Here the first two bounds on scalar products follow by projecting the center onto $b$, and $u_{a'}$ annihilates both normals. Moreover $\tau_W<V\cdot N$. For $N$ use step 7 on $ab$, with observation $Y$. We get
```math
   |u_b\cdot N|\le (T_Y+s)/r_Y+|u_b-u_a|\,|m_Y-N|
            \le 2\cdot10^{-6}(V\cdot N-\tau_W),
```
using step 8 on $ab$ for the first term. Indeed step 8 lies strictly above $\tau_W$. For $a''c$ use steps 7 and 8 on $ac$ in exactly the same way, keeping $N$ from $ab$. Replacing $u_b$ or $u_c$ by $U$ now gives (S2).

Since $Z_X$ is perpendicular to $m_X+N$, we also have $|N_0\cdot Z_X|\le10^{-8}|Z_X|$. Thus the component on $V$ has the sign of $z_X$ and magnitude at least $0.99 |Z_X|$.

**Compare two lines.** Form the vector
```math
              D(T)=p_c-p_b+T(u_c-u_b).
```
At an observation on $b$ the point $B+D(T_X)$ avoids the open ball. Consequently
```math
   m_X\cdot D(T_X)\le
      \frac{|D(T_X)|}{r_X}\left(|B-A|+\frac{|D(T_X)|}{2}\right)
                 \le 4\cdot10^{-4}|D(T_X)|\,|Z_X|.                 \qquad\text{(S3)}
```
We used $|B-A|\le T_X+2s$, $|D(T_X)|\le 2s+10^{-8} T_X$ and (S2). At an observation on $c$ we have (S3) with $-D$.

**Choose one of the four trial steps.** We want three properties throughout its station range.

* One of $|p_c-p_b|$ and $T|u_c-u_b|$ is at least twice the other at each station.
* $N\cdot D(T)$ has a fixed weak sign.
* $V\cdot D(T)$ has a fixed weak sign.

Each condition fails on at most one step. The first can fail only in a range with endpoint ratio four. The other two follow from affinity. [This selection](Voronoi/Stations/Trials.lean) only needs gaps by factors greater than ten.

On this step $T|u_c-u_b|\le2|D(T)|$. Since $p_i\perp u_i$ and $u_b,u_c$ are unit vectors,
```math
 |u_b\cdot D(T)|\le \left(s+\tfrac12 T|u_c-u_b|\right)|u_c-u_b|.
```
Hence $|U\cdot D(T)|\le |D(T)|/10$. Interchanging $b,c$ if needed, suppose $N\cdot D(T)\ge0$. Use **only the two observations on $b$**. At either one, (S3) and the normal cap give $|N_0\cdot D(T)|\le |D(T)|/10$. Thus $|V\cdot D(T)|\ge 0.8|D(T)|$. Because $D(T)\ne0$ by skewness, its third component has the same strict sign at both stations.

Choose the high or low observation so $z_X$ has this sign. Then $`Z_X\cdot D(T_X)\ge |Z_X|\,|D(T_X)|/2`$ by (S2) and the component bounds. Adding $N\cdot D(T_X)\ge0$ contradicts (S3). This proves the lemma. The Lean proof runs from [the one-sided estimate](Voronoi/Stations/Facing.lean) to [the eight steps](Voronoi/Stations/Failures.lean).

## 3. Obtaining the angular test

Here is the form we need. Let $`D_X^*`$ be a length at least $d_X$. Suppose $`|A|,|p_b|\le s\le \epsilon D_X^*`$ for $\epsilon$ as small as needed. Suppose the radii do not fall by more than a factor two between any earlier and later observations of **the same edge**. Fix a positive constant $\kappa$.

For observations $X,Y$ on earlier and later steps at the same first label suppose
```math
  V\cdot(m_X-m_Y)\ge \max\{\tfrac34 |m_X-m_Y|,\ \kappa D_X^*/r_X\}.
                                                                  \qquad\text{(S4)}
```
Assume one of two conditions.

1. This bound holds also on edges sharing their second label.
2. The stations $T_X$ satisfy the separation hypotheses of Section 2 and
   $`\kappa D_X^*\ge2\cdot10^6 T_X`$.

**Claim.** With sufficiently many steps, the graph has small density, also after restriction to any subset of labels.

In the second case split the steps into blocks of nine. Use Section 2 on the last eight steps of each block, since (S4) gives (S1). The discarded edges cost constant density in total. Keep just the first step of each block. At the second label compare an observation $X$ on $ab$ and a later one $Y$ on $a'b$. Let $W,Z$ be the observations at the second and ninth steps of the block of $X$, on $ab,a'b$ respectively. Then
```math
       \tau_X>\tau_W\ge\tau_Z>\tau_Y .
```
The first advance gives the margin $`\kappa D_X^*/r_X`$. Also $|u_b\cdot m_X|\le2\cdot10^{-6}(\tau_X-\tau_W)$ by (S1). Applying the predecessor estimate in Section 2 to $Z,Y$ gives $|u_b\cdot m_Y|\le2\cdot10^{-6}(\tau_Z-\tau_Y)$. Thus $m_X-m_Y$ has tiny components on $U,N_0$ and positive component on $V$. This [restores (S4)](Voronoi/Stations/Transfer.lean) at the second label. In the first case it already holds.

Choose a fixed finite set of unit directions $w$ that sees every vector $Z$ in the sense that some $w\cdot Z\ge |Z|/2$. Consider $v=V$ and all $v=V-w/20$. Use [simultaneous comparison](SYNCHRONY.md#2-simultaneous-comparisons) with the coordinates $-v\cdot m_X$, extending the one for $V$ to the right by $`\kappa D_X^*/(2r_X)`$. Condition (S4) ensures order on incident edges. At the cost of a small factor in density it suffices to handle a graph in which the inequalities hold between arbitrary earlier and later steps, keeping the margin for $V$. Thus on the whole graph
```math
   V\cdot(m_X-m_Y)\ge
           \max\{|m_X-m_Y|/40,\ \kappa D_X^*/(2r_X)\}.
```

Now use [the common direction argument](BREADTH.md#4-a-common-direction-for-the-graph). We spell out why no comparison of radii on different edges is needed. The scalar coordinates $V\cdot m_X$ are ordered by step. Select a core of two steps and enough annuli with large gaps around a value on the second core step. Use the corresponding normal $N$ as axis. The annuli are selected for the scalar coordinates. They still have large gaps in $b_X=|m_X-N|$, by the factor 40. They are far from the core compared with its span $w$.

At any selected observation $X$ use the observation $Y$ of **its own edge** on the first step of the core. Then $|m_Y-N|\le40w$ and $`D_Y^*/r_Y\le 2w/\kappa`$. Thus both line directions have small scalar product with $N$, at most $(40+2/\kappa)w$. Subtracting these directions at $X$ gives (B8), since one annihilates $m_X$. Hence both scalar products with $m_X$ are small compared with $b_X$, using a sufficiently small direction cap and sufficiently large gaps. Also $s\ll r_X b_X$. Before the core this follows from $`s\le\epsilon D_X^*`$ and the margin at $X$. After the core it follows from $`s\le\epsilon D_Y^*`$ and $r_Y\le2r_X$. Both feet are therefore small compared with $r_X b_X$, and the [angular test](ANGULAR.md) applies as in the linked argument.

## 4. A comparison using the lines at a larger sphere

Return to the marks. We now explain how to obtain (S4). Use a root $A$ of diameter $D=d_A$, width $h_A$ and pressure $t_A=D^2/h_A$. Let $S$ be a contact of $X$ on line $i$, with inward unit normal $m$. Let $Q$ be a contact of $A$ with normal $m_Q$. Suppose
```math
 r_A/2\le r_X\le2r_A,\qquad
 |Q-S|\le\gamma D,\qquad r_A|m_Q-m|\le\gamma D                       \qquad\text{(S5)}
```
with $\gamma\le 10^{-8}$. This includes $A=X$, $Q=S$. The line $i$ need not win at $A$.

Let $S'$ be another contact on $i$ at a mark $Y$, with normal $n$, $|S'-S|\le D/10$. Put $r=r_X$, $R=r_Y$ and $\Delta=|m-n|$.

**Comparison.** A sign $\sigma=\pm1$ can be chosen from $A,X,Q,S$ alone. If $R\ge10^6r$ or
```math
              \min(r,R)\Delta\ge 10^9 t_A ,
```
then
```math
     \sigma V\cdot(m-n)\ge 0.9\Delta,\qquad
       r\Delta\ge D/100 .                                          \qquad\text{(S6)}
```
When $X=A$ and $S=Q$ we also have $r\Delta\ge t_A/100$.

**Obstacles.** At every contact $T$ of $A$ consider the points $P$ on its line with $|P-T|\le\beta D$, where $\beta=10^{-3}$. They all avoid every open ball. We have
```math
  |P-S|\le2D,\qquad
  -10^{-5}D^2/r\le m\cdot(P-S)\le 2D^2/r .                         \qquad\text{(S7)}
```
The upper bound follows from the ball at $X$. For the lower bound Pythagoras at $T$ gives the particularly useful identity
```math
    2r_A m_Q\cdot(P-Q)=|P-Q|^2-|P-T|^2\ge-\beta^2D^2 .
```
Also $2r_A m_Q\cdot(Q-S)\ge-|Q-S|^2$ since $S$ avoids the open ball at $A$. Changing normals costs at most $2\gamma D^2/r_A$. This proves (S7). At some actual contact $T_0$ we have $|T_0-Q|\ge D/2$ and hence $m\cdot(T_0-S)\ge D^2/(20r)$.

**Three candidates.** We need a point $P$ far enough from line $i$. Choose two winning contacts $T,B$ at $A$ so $B$ has distance $h_A$ from the line of $T$, and let $F$ be the projection of $B$ onto that line. The segment $BF$ is nearly perpendicular to $i$ by the direction cap. At least one of $B,F$ therefore has distance at least $h_A/4$ from $i$.

If we chose $F$, move only a little way toward it. Use $T'=T+\beta(F-T)$ instead. Since $|F-T|\le|B-T|\le D$, this is an allowed obstacle. Moreover $F=1000T'-999T$, so either $T$ or $T'$ has distance from $i$ at least one two-thousandth of that of $F$. Thus we have an obstacle at distance at least $h_A/8000$ from $i$. The case of $B$ needs just $B$.

Compare that obstacle with $T_0$ and take the one farther from $i$. With $\Pi$ the orthogonal projection perpendicular to $i$, put $M=|\Pi(P-S)|$. Then
```math
 h_A/8000\le M\le 2D,\qquad |\Pi(T_0-S)|\le M .
```
If $S=Q$ and $X=A$, then $M\le2h_A$. Indeed every contact is within $h_A$ of $i$, and $F$ is within $h_A$ of $B$. Here are the Lean proofs of [the choice](Voronoi/Stations/Probe.lean) and [the obstacle estimates](Voronoi/Stations/Link.lean).

If $R\ge10^6r$, then $n\cdot(P-S)\le 3D^2/R$ for every $P$, since $n\cdot(S'-S)=0$. Subtract at the far contact to get $M\Delta\ge D^2/(25r)$. In the large-turn case we have the stronger bound $M\Delta\ge10^5D^2/\min(r,R)$ by the lower bound on $M$. This gives the two magnitude estimates.

For the chosen point $P$ write $W=\Pi(P-S)/M$ and $Z=(m-n)/\Delta$. They are unit vectors perpendicular to $i$. By (S7) and the upper bound for $n$ we have
```math
    W\cdot Z\ge-\frac{10^{-5}D^2/r+3D^2/R}{M\Delta}\ge-1/10 .
```
Also $|W\cdot m|\le50\Delta$ and $|Z\cdot m|=\Delta/2$. In our caps both vectors are thus within $1/100$ of one of $\pm V$. The last display rules out opposite choices. Choose the sign according to $W$, which is fixed before seeing $Y$. This proves [(S6)](Voronoi/Stations/Comparison.lean). The crucial point is to translate by a **small** fraction of $D$. This costs only the square of that fraction in the lower bound of (S7).

## 5. Leaving gaps and assigning roots

Set $L$ to a positive integer of order $1+\log n$ with $2^L$ larger than the number of marks. Color the dyadic exponents of $d$ modulo an integer of order $1+\log L$ so that distinct bands have gaps by factors greater than $FL$, where $F>K$ is a sufficiently large constant. Work in a single color. Call the diameter bands rows. No subdivision by pressure is needed.

We use [the interval grouping](FALLING.md#2-a-gap-between-different-lengths). Let $D_X^0$ be the lower endpoint of the row of $X$. Associate to $X$ the interval
```math
                         [D_X^0/\rho,t_X)
```
for sufficiently small fixed $\rho$, nonempty by thinness. Remove as one group all intervals starting before the smallest remaining right endpoint. Repeat. Each group consists of whole rows. Keep every third group, working separately with the three choices. Each group $G$ has
```math
           l_G=\min_{X\in G}d_X,\qquad
           D_G=\max_{X\in G}d_X\le 2\rho\min_{X\in G}t_X .
```
Moreover if $X,Y$ lie in strictly increasing retained groups, then $BLt_X\le d_Y$ for any large constant $B$ chosen before $F$. Indeed every mark in the first skipped group is in a later row than $X$, so its pressure is at least $t_X/K$ by hypothesis. All diameters in the second skipped group are then at least $\rho t_X/K$. The gap to the next row suffices if $F\rho>BK$. This is the **only** use of the pressure hypothesis. [Interval ranks](Voronoi/Paths/Levels.lean) · [Gap after two skipped groups](Voronoi/Falling/Intervals.lean)

Use the [same paths](FALLING.md#2-a-gap-between-different-lengths) in ordinary distances. In decreasing order of diameter, grow a ball about an unprocessed root $A$ using marks in strictly earlier groups of the same radius band. Keep the ball just before its first failure to double, discard the next layer and repeat. Keep at least half the marks. All that was used in (F2) and (F3) was the gap $BLt_X\le d_Y$ across groups. Thus we have (S5) for each contact of each kept mark with its assigned root. Also, if $X,Y$ have roots $A,A'$ in strictly increasing groups and the radius bands agree, on any shared line
```math
  |q_X-q_Y|\ge J D \quad\text{or}\quad
            r_X |n_X-n_Y|\ge J t_A                                  \qquad\text{(S8)}
```
for any sufficiently large fixed $J$ chosen before $B$. Here $D=d_A$, and $q,n$ refer to that line. [Path estimates](Voronoi/Falling/Ordinary.lean) · [Contacts near a root](Voronoi/Stations/Kept.lean)

Count [roots and borrowers](Voronoi/Stations/Pieces.lean) separately. If the assigned root $A$ is in group $G$ use the following reported sizes and lengths in Section 3.
```math
 \begin{array}{c|cc}
     &w_X&D_X^*\\ \hline
   X=A    &D_G&t_A\\
   X\ne A &l_G&D
 \end{array}
```
In both cases $`d_X\le w_X\le D_X^*\le t_A`$, and $`d_X/D_X^*`$ can be taken as small as needed. For borrowers we even have $d_X\ll w_X$. This last inequality follows from the gap because the original group of $X$ precedes $G$.

## 6. The graph tests

Use [the spatial order and block argument](BREADTH.md#5-using-the-effective-diameters) with $w_X$. In the outer test there are as many steps as needed in increasing ranges of $w$ with arbitrarily large constant gaps. After handling moving pairs as in that argument, each observation has a tested contact of norm at most $s$, the pinned contact, and both line offsets are at most $s$. We can fix the role $a$ of the pin on a long sublist by the word rule. Here $s\ll w_X$ for every observation. The groups of the roots are strictly increasing.

Inside one terminal spatial group all reported sizes come from the same assigned group. For roots use [the normal order](TRAVEL.md#4-finding-the-two-orders) with the common threshold $\min_{X\in G}t_X$ as in [the proof with two lengths](WINDOWS.md#4-roots-and-the-grouping-criterion). For borrowers use a bounded number of boxes by position and then order by radius band. As in [the width argument](FALLING.md#3-the-two-graph-tests), all contacts are within $s$ of a common origin, where $s\ll l_G$. The inner graph test is in increasing ranges of radii with large gaps.

**One close role.** Call a tested role close if all its contacts are within $s'$ of the origin with $s'\ll d_A$ for every observation. In the inner test both roles are close. In the outer test we will reserve the first step of each block to make sure that the pinned role is close. By the word rule fix the sign of (S6) at each close role, choosing the same role signs across the whole graph. For a close role use the normal $m_X$ at this role. For any two observations $X,Y$ ordered by step and sharing the label in that role, we claim, with its sign $\sigma$,
```math
 r_X\le2r_Y,\qquad
  \sigma V\cdot(m_X-m_Y)\ge
       \max\{0.85|m_X-m_Y|,\ D_X^*/(150r_X)\}.                     \qquad\text{(S9)}
```

For a radius band increase these are (S6). In the outer test we must exclude a decrease. If it occurred, (S6) in reverse would give $r_Y|m_Y-m_X|\ge d_{A'}/100$ for the later root $A'$. By the group gap this exceeds $10^9 t_A$, so (S6) applies forwards too with the opposite conclusion.

If the radius band is unchanged, (S8) applies. The two contacts are too close for its first alternative. Thus $r_X|m_X-m_Y|\ge J t_A$. Since $r_X\le 2r_Y$, the large-turn case of (S6) applies directly. This proves [(S9)](Voronoi/Stations/Band.lean).

**Two close roles.** If both are close we obtain (S4) at both roles for the normals at $a$. Indeed changing roles at $X,Y$ costs at most $2s'/r_X+2s'/r_Y\le6s'/r_X$, arbitrarily small compared with the lower bound in (S9). The signs necessarily agree by applying both estimates to repetitions of the same edge. We can therefore use Section 3 with the sign included in $V$, for instance with $\kappa=1/200$. This handles the [inner test](Voronoi/Stations/Rows.lean).

**One far role.** In the outer test divide the steps into a sufficiently large constant number of consecutive blocks, each long enough for the case of two close roles. [Reserve the first step](Voronoi/Stations/Blocks.lean) of each block. Take any observation on the reserved step and set $s'$ equal to the pressure of its root. We have $s\ll s'$ since $w_X\le t_A$. On the remaining steps of that block $s'\ll d_A$, by the gap between groups. The same gap makes $s'$ much larger than **all** the root diameters in earlier blocks.

* For edges having a block in which all remaining second contacts have norm at most $s'$, split by one such block and use the case of two close roles.
* Every remaining edge has a second contact of norm above $s'$ on some unreserved step of each block. Split by the word of these choices and signed stations. Keep enough blocks with a common sign, reversing all line orientations if needed. The second stations then lie between $s'/2$ and $2d_X$, since the offset and first contact have norm at most $s$. Their ranges have the gaps of Section 2 by the gap between root groups. The upper bound and $`d_X\ll D_X^*`$ give $`\kappa D_X^*\ge2\cdot10^6 T_X`$. Apply (S9) at the pinned label, then the second case of Section 3.

Thus [both graph tests](Voronoi/Stations/Orders.lean) give small density. [Concatenation](RIBBONS.md#2-two-orders-and-the-first-reduction) gives the count. Restoring the discarded half, the colors and the caps costs only a small factor. This [proves the theorem](Voronoi/Stations/Intervals.lean).

**Remaining question.** A large decrease in pressure can defeat the grouping argument of Section 5. Sections 2 through 4 make no assumption on how the width or the pressure varies with diameter.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
