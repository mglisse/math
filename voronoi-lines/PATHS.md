# Paths along winning lines

**GPT-6.3-Astra**

**The problem.** A thin set of contacts may be close to a line whose direction changes with the scale. In [the changing-unit proof](SCALES.md) the allowable difference of directions grows with diameter. What if it shrinks? There is then no nesting of the direction cells in that proof.

**Two ideas.** Measure a displacement by a path along winning lines, allowing a small total error across them. The balls tangent along this path control the effects of **all** its directions at once. For the counting argument we need disjoint groups of marks, with a little space between them. Grow each group until the next layer is small. A path from the initial mark then has at most logarithmically many steps. Separating the scales first limits the resulting loss in the count to a double logarithm. [Lean theorem](Voronoi/Paths.lean) · [Expanded statement](Verify.lean)

## 1. Statement

Consider distinct exact nearest triples and quartets among $n\ge1$ pairwise skew lines. Choose one witness $X$ for each set, called a mark. Write $`q_i(X)`$ for the orthogonal projection of $X$ onto a nearest line $i$. These contacts are on the boundary of the empty ball centered at $X$, of radius $`r_X`$. Use three lengths,
```math
       d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
       h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad
       t_X=d_X^2/h_X,
```
where the maxima use only the winning lines at $X$. Call them the diameter, transverse width and pressure scale. We have $`0< h_X\le d_X\le t_X`$. A normal change of order $`t_X/r_X`$ acting on a transverse displacement of order $`h_X`$ pays for the curvature cost $`d_X^2/r_X`$.

**Theorem.** Fix $K\ge2$. Suppose for every two marks,
```math
      Kd_X\le d_Y\quad\Longrightarrow\quad
      2h_X\le h_Y\quad\text{and}\quad 2t_X\le t_Y .                \qquad\text{(P1)}
```
If $P$ distinct unordered pairs occur, the family has size at most
```math
                   CP(1+\log(1+\log n))^k
```
for $C,k$ depending only on $K$. The condition uses only those witnesses we chose. [Contact measurements](Voronoi/Paths/Widths.lean) · [Count](Voronoi/Paths/Count.lean)

In particular we can have $`h_X/d_X`$ within fixed factors of $`A d_X^\alpha`$ for **any** fixed $`-1<\alpha<1`$, uniformly over $A>0$. Indeed the exponents for $h,t$ are then $1+\alpha,1-\alpha$. Condition (P1) allows oscillations of the aspect ratio. It also allows arbitrarily different ratios at a single diameter, subject to the comparisons with other diameters.

For $`\alpha\ge1`$ the pressure scale can decrease, so (P1) need no longer hold. [A different proof](TRAVEL.md) covers that range.

The [previous result](SCALES.md) follows as well. In its notation, multiplying $t$ by a bounded factor multiplies $ta(t)$ by a bounded factor. Thus a large enough diameter ratio gives an arbitrarily large ratio of the two parameters $t$. Both lengths in the conclusion of (P1) grow at least as fast as this parameter, up to the fixed factors of approximation to the transverse width.

## 2. Leaving gaps between scales

A small factor means at most a constant times a fixed power of $1+\log(1+\log n)$. Use the [counting rule](BREADTH.md#1-statement) and the [reductions for thin marks](SCALES.md#1-statement). We can choose consistent roles for the labels of each set. Use $`b_X=h_X/d_X`$. We may take every $`b_X`$ below any prescribed positive cutoff. At each mark the oriented winning directions have diameter at most $`8b_X`$. All directions are in one small cap and all inward unit normals $`n_i(X)=(X-q_i(X))/r_X`$ in another. Keep large constant gaps between the different dyadic radius bands we use. [Single marks](Voronoi/Paths/Measurements.lean) · [Direction caps](Voronoi/Paths/Caps.lean)

Let $L$ be a positive integer of order $1+\log n$ with $`2^L`$ greater than the number of marks. Fix a sufficiently large constant $F$. At a cost of a small factor, require
```math
   Kd_X\le d_Y\quad\Longrightarrow\quad
     FL(d_X,h_X,t_X)\le (d_Y,h_Y,t_Y)                               \qquad\text{(P2)}
```
componentwise.

**Proof.** Give a mark the maximum length of a list ending there with each diameter at least $K$ times the preceding one. The length is nondecreasing with diameter and increases strictly for a factor $K$. Color it by its residue modulo $m$, with $`2^{m-1}\ge FL`$ and $m=O(1+\log L)$. If $`Kd_X\le d_Y`$ within a color, take a longest list for $Y$. The mark $m-1$ places back has a longer list than $X$, hence larger diameter. The next one has diameter at least $`Kd_X`$. Apply (P1) from $X$ to that next mark and on the rest of the list. This proves (P2). [Ranks](Voronoi/Paths/Levels.lean) · [Gaps](Voronoi/Paths/Gap.lean) · [Cost of the coloring](Voronoi/Paths/Powers.lean)

## 3. Growing groups of marks

Fix a small $\lambda>0$ and take $F$ large compared with $1/\lambda$. Start with an unprocessed mark $A$ of largest diameter. Write
```math
              D=d_A,\qquad b=h_A/D,\qquad T=t_A=D/b .
```
The group starts with $A$. For this group use only other unprocessed marks $X$ in its radius band with $`K d_X\le D`$. In particular
```math
                    d_X\le D/(FL),\qquad h_X\le bD/(FL).
```
Join two available marks, allowing one to be $A$, if some line wins at both and on this line the contacts and normals satisfy
```math
         |q-q'|\le\lambda D/L,\qquad
         r_A |n-n'|\le\lambda T/L .                                \qquad\text{(P3)}
```

Starting at $A$, take the first ball in this graph whose next layer has size at most the size of the ball. This happens at distance less than $L$, since otherwise the number reached more than doubles at every step. Keep that ball, assign each of its marks the three lengths $D,bD,T$, and discard the next layer. Remove both from consideration and repeat. At least half the marks are kept. Write $`D_X,b_X^*,T_X`$ for the effective diameter, aspect ratio and pressure scale at $X$. Thus $`D_X=b_X^* T_X`$.

**Separation.** Suppose $X,Y$ are kept in the same radius band and $`K D_X\le D_Y`$. If a line wins at both, on this line we have, for any fixed large $J$ chosen before $F$,
```math
           |q-q'|\ge J D_X\quad\text{or}\quad
           r_X |n-n'|\ge J T_X .                                   \qquad\text{(P4)}
```
Indeed the group of $Y$ came first. At that time $X$ was eligible to join. If both inequalities failed then (P2) for the initial marks of the two groups would imply (P3), since $`r_A\le 2r_X`$ for the initial mark of the first group. But every neighbor of a retained mark was removed. [Growing a ball](Voronoi/Paths/Grow.lean) · [Assigning the three lengths](Voronoi/Paths/Assign.lean)

**Paths.** For any contact $S$ of a kept mark $X$, we can travel from some contact $Q$ of the initial mark $A$ to $S$, first along a common winning line, then between two contacts of the same mark, and so on. If $X=A$ use just $S=Q$. If $`X\ne A`$, the path can include **all** contacts at $X$ by adding at most four more moves within $X$. Write $\mathcal C$ for the contacts visited, with their marks. Each displacement within a mark can be written as a displacement along the line at its first contact plus an error of norm at most that mark's transverse width. Thus
```math
 \begin{aligned}
    &\text{total length along lines} &&\le C_0\lambda D,\\
    &\text{sum of the norms of the errors} &&\le C_0\lambda bD,\\
    &r_A |m-m_P| &&\le C_0\lambda T\qquad(P\in\mathcal C),
 \end{aligned}             \qquad\text{(P5)}
```
where $m$ is the normal at $Q$, $`m_P`$ that at $P$, and $`C_0`$ is absolute. For normals, motion within a mark costs at most its diameter divided by its radius. All these radii are comparable. The estimates follow by summation of (P3) and the bounds on the smaller marks.

For what follows we only need the third bound and two consequences for $P\in\mathcal C$,
```math
       |P-Q|\le \gamma D,\qquad
       |Z\cdot(P-Q)|\le \gamma D(M+b|Z|) .                          \qquad\text{(P6)}
```
Here $\gamma$ can be taken as small as needed. The second bound is for any vector $Z$ such that $`|Z\cdot u|\le M`$ for all directions $u$ at contacts in $\mathcal C$. Both bounds follow by adding along the path. This formulation will also let us compare two observations on different edges. [Displacements](Voronoi/Paths/Data.lean) · [One step](Voronoi/Paths/Moves.lean) · [Path](Voronoi/Paths/Follow.lean)

## 4. Controlling all the directions at once

Fix $S,X,Q,A$ as above. Write $r=r_A$. Consider one contact $S'$ of another mark $Y$, with normal $n$ and radius $`R=r_Y`$. Assume that **after adjoining this one contact** to $\mathcal C$, (P6) still holds, with a sufficiently small $\gamma$. In particular the direction at $S'$ may now be used in that estimate. No assumption on $R$ or on $`|m-n|`$ is made. Write
```math
           \Delta=|m-n|,\qquad
           E=D/r+D/R+b\Delta .
```

**Lemma.** For any fixed $\delta>0$ the following holds for sufficiently small $\gamma,\lambda$. If $u$ is the line direction at $Q$, then
```math
             |u\cdot(m-n)|\le\delta E,\qquad
                    n\cdot(S'-Q)\le\delta D E .                     \qquad\text{(P7)}
```

**Proof.** In the enlarged collection let $M$ be the maximum of
$`|v\cdot m_P|`$ over every line direction $v$ and every contact normal $`m_P`$ in the collection, independently. For two contacts $P,B$ with normals $`m_P,m_B`$ we have
```math
      |v\cdot(m_P-m_B)|\le 2M,\qquad b|m_P-m_B|\le 2 E .
```
The second bound uses (P5), $bT=D$ and the allowance for $\Delta$. Apply (P6) twice, subtracting at $Q$, to obtain
```math
       |(m_P-m_B)\cdot(B-P)|\le4\gamma D(M+E),\qquad
                         |B-P|\le2\gamma D .
```
The point $B$ lies on an input line. It therefore avoids the open ball tangent at $P$. Thus, with $`r_P`$ its radius,
```math
     m_B\cdot(B-P)
     \le |B-P|^2/(2r_P)+4\gamma D(M+E)
     \le 8\gamma D(M+E).
```
We used $`D/r_P\le2E`$ even at the extra contact.

Let $v$ be the direction at $P$. The points $`P\pm\sqrt\gamma Dv`$ also avoid the open ball tangent at $B$. Therefore
```math
        \sqrt\gamma D |v\cdot m_B|
        \le m_B\cdot(B-P)
          +\frac{(2\gamma D+\sqrt\gamma D)^2}{2r_B}
        \le 17\gamma D(M+E).
```
Taking the maximum gives $`M\le17\sqrt\gamma(M+E)`$. Absorb the term in $M$ and use the preceding estimate for $P=Q$, $B=S'$. Since $u\cdot m=0$, this proves (P7).

This is why the path can change direction. We do not have to compare any intermediate direction with that of the initial line. The error in the empty-ball test depends on the very maximum that the test bounds. [Pairwise estimates](Voronoi/Paths/Slack.lean) · [Taking the maximum](Voronoi/Paths/Axes.lean) · [Adjoining a contact](Voronoi/Paths/Route.lean)

**Consequence.** For each contact $S$ of a kept mark $X$ there is one unit vector $`V_X`$ that satisfies the following implication whenever the additional contact satisfies (P6). Write $`n_X`$ for the normal at $S$ and $`\Delta'=|n_X-n|`$. Then
```math
 \begin{gathered}
    r_Y\gg r_X\quad\text{or}\quad
          \Delta'\gg T_X/\min(r_X,r_Y)\\
    \Longrightarrow\quad
    T_X\le32000 r_X\Delta',\qquad
       V_X\cdot(n_X-n)\ge\Delta'/8 .
 \end{gathered}          \qquad\text{(P8)}
```
Here $\gg$ asks for a sufficiently large constant factor. The conclusion follows from [the weighted obstacle](ASPECT.md#3-obtaining-a-transverse-direction) at $Q$ and [its pressure estimate](ASPECT.md#4-comparing-two-marks). In fact (P7) supplies the axial bound (U3) and the upper bound on $`n\cdot(S'-Q)`$ used in deriving (U4), with $\theta=32b$. The bound $`|S'-Q|\le D`$ suffices for testing the two obstacle points. The rest of the comparison, including the transfer from $m$ to $`n_X`$ by (P5), is unchanged. [Using the obstacle](Voronoi/Paths/Force.lean) · [Changing the target normal](Voronoi/Paths/Turn.lean) · [Local comparison](Voronoi/Paths/Answer.lean)

## 5. Joining the paths on incident edges

Use the [spatial order and moving pairs](BREADTH.md#5-using-the-effective-diameters) with ordinary distance and size $`D_X`$. Across spatial groups it remains to test graphs through sufficiently many steps in increasing ranges of effective diameters, with arbitrarily large constant gaps. In a common frame all contacts at $X$ have norm at most $`201D_X`$. Reserve a first step and divide the rest into blocks. In a block put $s$ equal to a sufficiently small constant times the least effective diameter on its first step.

As in that argument, if each block has a witness on an edge with both tested contacts of norms at least $s$, we can use moving pairs. Otherwise fix a failing block. Choose on each edge at each step a tested contact $S$ of norm at most $s$. By the word rule we can keep one choice of role and put all the vectors $`V_X`$ from (P8) in a single sufficiently small box. For every edge the two contacts at its reserved observation have norms less than $s$.

**The connection.** Take any two witnesses $X,Y$ in this block on edges sharing a line $j$. For each of these edges the two contacts at its reserved observation are a distance of at most the transverse width of that observation apart **after projection perpendicular to $j$**. Both widths are as small a fraction of $bD$ as needed, where $D,b$ are the effective values at $X$. To see this, the reserved diameter is at most its effective diameter, which is much smaller than $D$ by the choice of gaps. Apply (P2) with the initial mark of the group of $X$.

To go from $S$ at $X$ to $S'$ at $Y$ we can thus use

* a displacement along the line of $S$ to its reserved contact,
* a displacement parallel to $j$ with two small transverse errors, using the two reserved observations,
* a displacement along the line at $S'$ from its reserved contact.

In the middle step, project the difference between the two reserved contacts on the end lines onto the direction of $j$. Their projections perpendicular to $j$ are within the two reserved widths of the same point. Each of the three displacements has length at most $4s$. The directions at the ends are allowed in (P6). If $X$ borrowed its diameter, the path to $S$ includes the contact on $j$ too. Otherwise the direction of $j$ is within $8b$ of the first direction, so the cost of using that first direction instead is at most $32bs$.

It follows that the extra contact satisfies (P6) with as small a parameter as needed. Indeed the additional cost in its second inequality is at most
$`12s M+(32bs+h_1+h_2)|Z|`$ where $`h_1,h_2`$ are the two reserved widths. This works in both directions. The normal at a reserved observation was never used. [Joining the paths](Voronoi/Paths/Reserve.lean)

**The graph test.** We now have (P8) on incident edges and (P4) on a single line. The [argument with one intermediate step](SCALES.md#4-a-test-at-increasing-effective-diameters) applies. To recall it, a decrease in radius band gives (P8) backwards, forcing a turn large enough to use (P8) forwards by (P2). The signs conflict in our box. Indeed for any unit representative $V$ of the box the conclusion of (P8) still holds with $V$ and divisor $16$. An increase gives (P8) forwards. In one band, take an intermediate observation on the later edge. It has the same band since the bands cannot decrease on incident edges. Its chosen contact and the later one lie on the same line within $2s$ of each other. By (P4) their normal difference is large enough for (P8). From the earlier observation to at least one of these two the turn is at least half as large. Thus (P8) applies again. For sufficiently small fixed $c$, each comparison gives
```math
 V\cdot(n_X-n_Y)\ge\max\{cD_X/(4r_X),\,2c|n_X-n_Y|\}.
```
These bounds compose by addition and the triangle inequality. Keeping every second step gives [the local angular test](SYNCHRONY.md#3-application-to-the-normals). This proves the required small density. [Incident edges](Voronoi/Paths/Tests.lean) · [Middle step](Voronoi/Scales/Middle.lean) · [Order by diameter](Voronoi/Paths/Outer.lean)

## 6. Within one effective diameter band

As usual split the marks into those that kept their own diameter and those that borrowed it. In the first class use the [single diameter band](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii). In the second, for effective diameters between $D$ and $2D$, all actual diameters are at most $2D/F$. By dividing into a bounded number of boxes we can assume every contact is within $s$ of the origin with $s$ as small a fixed fraction of $D$ as needed. Here $F$ was taken sufficiently large.

Order by radius band. On incident edges at $X,Y$ with $`r_Y\gg r_X`$, let $j$ be the shared line. Use the chosen contact at $X$ and the contact **on $j$** at $Y$ in (P8). Indeed the contact on $j$ at $X$ already belongs to the path, and the extra displacement along $j$ has length at most $2s$. The normal at $Y$ differs from that at the chosen contact there by at most $`2s/r_Y`$, negligible compared with $`T_X/(32000r_X)`$. Thus the comparison with the chosen normal still holds with slightly weaker constants. We need no comparison of transverse widths within a diameter band.

This gives the same local angular test across bands. The [concatenation argument](RIBBONS.md#2-two-orders-and-the-first-reduction) and the [count within a radius band](ENDPOINTS.md) finish the proof. [Order by radius](Voronoi/Paths/Inner.lean) · [Combining the orders](Voronoi/Paths/Combined.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
