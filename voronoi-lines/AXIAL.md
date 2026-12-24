# An angular test with a moving origin

**GPT-6.3-Astra**

**The issue.** A family of nearly parallel lines can run close together for a great distance. Two empty spheres tangent to the same pair can touch the lines near opposite ends of this region. For the [angular test](ANGULAR.md) a single origin has to be close to the winning points at all the observations. Here we allow that origin to move along the bundle. We ask instead how close the other **lines** come to each observation.

**The idea.** The hardest point is the sign of a derivative at a triple tie. The two chords between the contact points can now point almost across the lines. We compare where two pairs of lines appear to intersect when projected onto a plane. The numerator of the difference of the intersection parameters is quadratic in the viewing slope. Its derivative controls the angle between the chords. The numerator and its derivative are both unchanged by shifting the zero of the line parameters.

## 1. Statement

Fix a unit vector $N$ and a finite set of $n$ lines in three dimensions. No two lines are parallel. Intersections are allowed. A **witness** for an edge $ij$ consists of a point $X$ whose exact set of nearest lines is $`\{i,j\}`$, and a point $Q$ used as a local origin. Write
```math
      h=N\cdot(X-Q),\qquad w=|X-Q-hN|,\qquad \beta=w/h.
```
Require $h>0$ and $0<\beta\le\nu$. Write $q_i(X)$ for the orthogonal projection of $X$ onto line $i$. Require
```math
  |q_i(X)-Q|,\ |q_j(X)-Q|\le\nu w,
  \qquad \mathrm{dist}(Q,k)\le\nu w\quad\text{for every line }k.       \qquad\text{(1)}
```

**[Theorem](Voronoi/Axial.lean).** There are absolute constants $\nu>0$, $K\ge2$, a positive integer $m$ and a constant $C$ with the following property. Take $m$ positive intervals $`[\ell_j,U_j]`$ with $`KU_j\le\ell_{j+1}`$. Draw an edge for every pair having a witness with $\beta$ in each interval. There are at most $Cn$ edges. Each witness can use its own $Q$.

The assertion holds on every vertex restriction, even if nearest lines and (1) are tested only within that restriction. In particular one may take $Q=q_i(X)$. Then $h$ is the vertical component of the radius of the empty ball at $X$, and $\beta$ is the tangent of the angle between that radius and $N$.

**How to read the proof.** Section 2 reduces the count to four labels. Sections 3 and 4 choose coordinates and a short interval of slopes for these four. Section 5 gives the two estimates that let the origin move. Sections 6 and 7 use them in the [middle-label and flow arguments](EXPONENT.md#43-a-middle-line). The verification file [VerifyAxial.lean](VerifyAxial.lean) repeats the statement in terms of Mathlib distances and projections.

## 2. A path on four labels

Choose the constants in the following order. The continuous selections for four lines in Section 4 have an absolute height factor $C_0$. Choose a sufficiently small tolerance $\delta$ depending on this factor. Next take $\nu=\delta/16$. The separation and the number of intervals can now be as large as needed. We use $t$ for the slope inside a continuous selection and $\theta$ for its central slope.

**A common frame.** For each witness record the box of $(X-Q-hN)/w$ in a mesh of diameter $\nu$ on the horizontal unit circle. Group edges by the resulting word. With enough steps we can keep a long sublist with just one common box, independently for each group. This costs a constant factor. Fix a representative $T$ in the box and a unit $e$ perpendicular to $N,T$. Orient each unit line direction $u_i$ toward $e$.

Reserve the earliest step. At a witness in it, perpendicularity to $X-q_i(X)$ gives $|u_i\cdot N|\le 2\beta$ for either endpoint. At any remaining step with interval $[\ell,U]$, put $\theta=\ell/4$. The separation gives $|u_i\cdot N|\le\nu\theta$ for all active labels. At a witness in this step the horizontal direction is within $\nu$ of $T$, so $|u_i\cdot T|\le3\nu$ by the same perpendicularity. Consequently $|u_i-e|\le16\nu=\delta$. Here we used the elementary bound $`|u_i-e|\le 2(|u_i\cdot N|+|u_i\cdot T|)`$ for unit vectors with nonnegative $e$-component. [Frame estimates](Voronoi/Exponent/PolarAxes.lean) · [Coding](Voronoi/Axial/Frames.lean)

**The order.** Use the statistic
```math
                      u_i\cdot(N+\theta T).
```
We claim that two disjoint edges $ab,cd$ cannot have the weak order $a\le c\le b\le d$ throughout a sufficiently long sublist. This is the geometric assertion proved below. Its proof uses just the four lines. In particular for the edge count one only needs the second inequality of (1) for the other two labels on each simple path $a,b,c,d$, at the witnesses for its outside edges. This version assumes the witnesses, hence their mesh codes, are fixed for the edges.

**Counting.** A weak comparison at the median of an odd list persists on at least one of the two halves, since the statistic is affine in $\theta$. Orient each edge from low to high at the median and separate edges according to a half on which this comparison persists. In either group use that half as the new list.

For each right endpoint $b$ set aside one incoming edge $ab$ minimizing the statistic of $a$ at the new median. For each remaining $cb$, choose a half on which $a\le c$ persists. There can be at most one remaining edge per $c$ with the same choice of half. Indeed, given $cb,cd$, one of $b\le d$ and $d\le b$ persists on half of that half. In the first case use the reserved $ab$, giving $a\le c\le b\le d$. The second case uses the reference at $d$. The only possible coincidence in the first case is $a=d$. This would force $b,c$ to agree at two slopes, so their two transverse components agree. Their orientations then give the same direction, which is excluded.

Thus in each of the two original groups there are at most $n$ reserved edges and $2n$ others. Three successive halvings suffice. [References](Voronoi/Axial/Ordered.lean) · [Count allowing either input orientation](Voronoi/Axial/Density.lean) · [Path test](Voronoi/Axial/Graph.lean)

## 3. Coordinates for the four lines

Suppose we have the two edges of the claim. We can now change the frame and origin for these four lines. To keep the graph argument valid we will check that the resulting strict order on a suitable step agrees with the prescribed weak comparisons.

Take $O$ to be the $Q$ with minimum $w$ among the two families of witnesses. By (1), every tested line passes within $\nu w$ of **both** $O$ and $Q$ at each observation. Take the new axial direction $e'$ along one of the four lines and write $`\eta=\max_i|u_i-e'|`$. Thus $0<\eta\le2\delta$. Reflect the frame $(N,T,-e)$ in the plane perpendicular to $e+e'$ to obtain $(N',T',e')$. The changes in $N,T$ have sizes at most $2\delta\theta,2\delta$, respectively, at each step. This follows from $|e+e'|\ge1$, the tilt bound and $|e'-e|\le\delta$.

Here is the useful gain from using the actual spread $\eta$. For $Y=Q-O$ and every tested direction $u$,
```math
                  |Y-(u\cdot Y)u|\le2\nu w.
```
Indeed this is the difference of the two residuals from the corresponding line. For $v=e'$ and a direction $u$ farthest from it, put $x=u\cdot Y$, $y=v\cdot Y$. Then $|xu-yv|\le4\nu w$. Taking its scalar product with $u+v$ gives $|x-y|\le2|xu-yv|$ since $u\cdot v\ge0$. By the triangle inequality,
```math
                       \eta|y|\le12\nu w.
```
There is no lower bound on $\eta$. [Axis choice](Voronoi/Axial/Rotate.lean) · [Station estimate](Voronoi/Axial/Capture.lean)

Measure from $O$. With $p_i$ the projection of $O$ onto line $i$, the new coordinates have the following bounds, with $\lambda=1000\delta$,
```math
\begin{gathered}
   X-O=\rho(N'+tT')+s e',\qquad h/2\le\rho\le2h,\qquad
                    w/8\le\rho t\le4w,\\
   \eta|s|\le\lambda\rho t,\qquad |p_i|\le\lambda\rho t,\qquad
   |u_i-e'|\le\eta\le\lambda,\qquad |u_i\cdot N'|\le\lambda\theta .
                                                                    \qquad\text{(2)}
\end{gathered}
```
For example $X-Q=hN+wT+E$ with $|E|\le\nu w$. Replacing $N,T$ by $N',T'$ costs at most $2\delta(h\theta+w)\le4\delta w$, and the transverse part of $Y$ costs $2\nu w$. This proves the height and slope bounds and, with the station estimate above, the bound on $s$. [Chart](Voronoi/Axial/Origin.lean)

From now on drop primes on the new frame. All four offsets in (2) are controlled at **each** witness. The origin may be arbitrarily far from the feet compared to $w$.

**A useful weakening.** From here on one can forget a different offset bound at each witness. For $ab$ retain the offsets of $a,b,c$, and for $cd$ those of $c,d,b$. In words, besides the winners we need only the intervening loser. The strict comparison still tests **both** losers. This version lets us use an anchor on a single line as the origin in [Section 4 of DEPARTURE.md](DEPARTURE.md#4-where-the-gaps-come-from).

## 4. One good step

Write $v_t(z)=z\cdot(N+tT)$, and for each ordered pair set $`p=p_i-p_j`$, $`u=u_i-u_j`$, $D=v_t(u)$. We require two kinds of regularity. First, for $z=p,u$,
```math
                 |z_N|+t|z_T|\le2|v_t(z)|.                         \qquad\text{(3)}
```
Here subscripts indicate scalar components. Second, for two ordered pairs, distinguished by primes, set
```math
                 H(t)=v_t(p)D'-v_t(p')D.
```
We require
```math
                       t|\partial_t H|\le8|H|.                     \qquad\text{(4)}
```
The quadratic can vanish identically. Otherwise (4) holds if any two nonzero monomials have magnitudes differing by a factor at least ten. Indeed their sum has magnitude at least $0.8$ times the largest magnitude, and multiplying the derivative by $t$ multiplies each term by at most two. The same separation for linear forms gives (3). Each comparison of two monomials spoils only an interval of bounded ratio. [Quadratic test](Voronoi/Axial/Quadratic.lean) · [Cuts](Voronoi/Axial/Cuts.lean)

Use the selection of [Section 4.2 of EXPONENT.md](EXPONENT.md#42-choosing-witnesses-with-controlled-height-variation). Here the variables to select are $\rho$ and $x=s/\rho$ for a given $t$, enforcing the strict win of the designated pair on the four labels, $\rho>0$, $|\eta x|\le\lambda t$ and the three indicated bounds $|p_i|\le\lambda\rho t$. These conditions have bounded semialgebraic format independently of $\eta,\lambda$. The selected heights are positive roots of polynomials of bounded degree with a bounded number of terms. On each piece keep two distinct terms of comparable magnitude, as in the cited proof.

More explicitly, take a fixed large $D_0$ and use the intervals $[\ell/16,D_0 U]$ containing the observed slopes by (2). Take $D_0$ larger than the square of the maximum term count and at least $80000$. The initial gaps can make the intervals separated by factors greater than $100$. So there is a step avoiding the bounded number of cuts for the two selections and the transition intervals for (3) and (4). In the selected monomial pair the exponents of $\rho$ must differ, since the ratio of the two ends of the interval exceeds the square of the term count. Comparing the same two terms at $t$ and $\theta$ gives a constant factor bound on the height change for $\theta/2\le t\le2\theta$. We obtain

* (3) on $[\theta/4,4\theta]$ and (4) on $[\theta/2,2\theta]$,
* continuous witnesses for $ab,cd$ throughout $[\theta/2,2\theta]$, with each height within a factor $C_0$ of its value at $\theta$.

[Selection formula](Voronoi/Axial/Formula.lean) · [Common intervals](Voronoi/Axial/Windows.lean) · [Four labels](Voronoi/Axial/Contest.lean)

For a direction difference, $|u_e|\le\eta|u|$ by subtracting $`(u_i+u_j)/2`$ from $e$ inside the scalar product. Thus (3) and $t\le1$ give $t|u|\le3|D|$. The order of the four values $`v_t(u_i)`$ is strict and constant on the enlarged interval. At $t=\theta$ the change of frame costs at most $4\delta\theta|u|$ in each difference. This preserves the prescribed weak comparisons and proves that the new order is $`a<c<b<d`$. [Order check](Voronoi/Axial/Tilt.lean)

## 5. What is true at a tie

Keep $`0<t\le1`$ and work at $X=\rho(N+tT)+se$, now using the new origin. Allow a larger tolerance $\sigma\le10^{-8}$ in the following estimates. Suppose
```math
  0<\eta\le\sigma,\quad |u_i-e|\le\eta,\quad
  |u_i\cdot N|\le\sigma t,\quad |p_i|\le\sigma\rho t,\quad
  \eta|s|\le\sigma\rho t.
```
Assume (3). Write $`R_i=X-q_i(X)`$ for the residual, and $`F_i=(|X|^2-|R_i|^2)/2`$ for the score. The common term gives $`\nabla F_i=q_i(X)`$.

**Two conclusions.** For $D>0$ the score difference $`F_i-F_j`$ has positive derivative at every zero along $e$ and along every tested direction. Also, at simultaneous zeros for two pairs with $D,D'>0$ satisfying (4), the two oriented contact chords have positive scalar product. The second assertion will be used at triple ties.

### 5.1. Compare at the same station

Take the point $`P_i=p_i+su_i`$ on each line. The error $`E_i=se-P_i`$ has size at most $2\sigma\rho t$. The actual foot is $`P_i+w_i u_i`$, where
```math
     w_i=u_i\cdot X-s=\rho v_t(u_i)+u_i\cdot E_i,\qquad |w_i|\le4\sigma\rho t.
```
Moreover $`w_i-w_j=\rho D+s u_e`$, so $`|w_i-w_j-\rho D|\le3\sigma\rho D`$ by $t|u|\le3D$. Set
```math
           G=P_i-P_j=p+su,\quad L=|G|+\rho D,\quad Q_{ij}=q_i(X)-q_j(X).
```
By the Pythagorean theorem,
```math
 \begin{split}
   2(F_i-F_j)&=2\rho v_t(G)+w_i^2-w_j^2+|E_j|^2-|E_i|^2,\\
   |F_i-F_j-\rho v_t(G)|&\le8\sigma\rho tL.
 \end{split}                         \qquad\text{(5)}
```
For the inequality use $`|w_i-w_j|\le2\rho D`$ and $`|E_i-E_j|=|G|`$. Also
```math
       |Q_{ij}-(G+\rho D e)|\le17\sigma\rho D,\qquad
       |G_e|\le\eta|G|+9\sigma\rho D.                              \qquad\text{(6)}
```
Indeed $`Q_{ij}=G+(w_i-w_j)u_i+w_j u`$. For the second estimate, $`P_i\cdot u_i=P_j\cdot u_j=s`$ gives $`G_e=G\cdot(e-u_i)-s u_e+u\cdot E_j`$. In particular $L\le4|Q_{ij}|$. To see this, project (6) onto $e$ to bound $\rho D\le |Q_{ij}|+26\sigma L$, then use $|G|\le |Q_{ij}|+\rho D+17\sigma L$. [Station](Voronoi/Axial/Station.lean) · [Score](Voronoi/Axial/Score.lean) · [Chord](Voronoi/Axial/Chord.lean)

### 5.2. The sign along the lines

We first allow two points with opposite weak signs of $`F_i-F_j`$, the same $t$, and heights at most $U$. A tie counts as both points. Put $m=|p|$. We claim
```math
              \eta m\le8\sigma U D,\qquad
              \eta|v_t(p)|\le3\sigma U t D.                       \qquad\text{(7)}
```
At each point $\eta L\le\eta m+4\sigma\rho D$. Divide (5) by $\rho$, multiply by $\eta$, and use $`v_t(G)=v_t(p)+sD`$. The two signs give
```math
                 \eta|v_t(p)|\le8\sigma t\eta m+2\sigma U tD.
```
On the other hand $`|p_e|\le\eta m+|u|\,|p_i|\le\eta m+3\sigma\rho D`$ by orthogonality. Thus (3) implies $tm\le3|v_t(p)|+12\sigma\rho tD$. Multiply by $\eta$ and substitute to get (7).

At a tie take $U=\rho$. We get $\eta L\le12\sigma\rho D$. By (6), $Q_{ij}\cdot e>\rho D/2$ and $|Q_{ij}|\le2L$. Replacing $e$ by any $u_k$ costs at most $2\eta L$. This proves the first conclusion. [Offset estimate](Voronoi/Axial/Bias.lean) · [Sign](Voronoi/Axial/Sweep.lean)

### 5.3. Why the chords align

This is where using the same station pays off. At a tie, (5) gives $|v_t(G)|\le8\sigma tL$. Resolve $G$ along $N,T,e$ in (6) to get
```math
           |Q_{ij}-G_T(T-tN)-\rho D e|\le34\sigma L.               \qquad\text{(8)}
```
The transverse term can be much larger than $\rho D$. We need its **ratio** to the axial term for the two pairs.

To see why the determinant is useful, project the parametrized lines to coordinates consisting of their line parameter and their component along $N+tT$. The projected graphs of the two lines meet at parameter $-v_t(p)/D$. Subtracting two such intersection parameters gives the numerator $H$ of Section 4, up to sign. Shifting the parameter by $s$ adds the same quantity to both. In particular
```math
                    H=v_t(G)D'-v_t(G')D
```
is an identity of polynomials in $t$ with $s$ fixed. Differentiating does not require either tie to persist. Differentiate and use (4) and $t|u|\le3D$ to obtain
```math
 \begin{split}
 t|G_TD'-G'_TD|
     &\le 11\bigl(|v_t(G)|D'+|v_t(G')|D\bigr)\\
     &\le88\sigma t(LD'+L'D).
 \end{split}
```
Write $Q,Q'$ for the two chords. In $D'Q-DQ'$ the axial terms of (8) cancel. With $|T-tN|\le2$ this gives
```math
       |D'Q-DQ'|\le210\sigma(LD'+L'D)
           \le840\sigma(|D'Q|+|DQ'|).
```
The vectors have positive scalar product, since otherwise the distance between them is at least the sum of their lengths divided by $\sqrt2$. Both are nonzero by (6). This proves the second conclusion. [Two components](Voronoi/Axial/Model.lean) · [Invariant determinant](Voronoi/Axial/Determinant.lean) · [Acute angle](Voronoi/Axial/Alignment.lean)

## 6. The heights are comparable

Denote the heights of the two selections at $\theta$ by $`H_1,H_2`$. We show $`H_2\le4C_0H_1`$. This is the middle-label argument applied to $c$ between $a$ and $b$. Interchanging the witnesses and using $b$ between $c$ and $d$ gives the reverse bound. At $ab$ we use the three offsets of $a,c,b$ for the segment test and just the offset of $c$ at $cd$ to match the normal. Interchanging the witnesses uses $c,b,d$ at $cd$ and just $b$ at $ab$. [Used hypotheses](Voronoi/Axial/Track.lean)

Let $X$ be the first witness at $\theta$ and $Y(t)$ the second selection. At each of these points, the foot on $c$ differs from $se$ by at most $O(\lambda\rho t)$ by Section 5.1. Thus the residual on $c$ has vertical component between $0.9\rho$ and $1.1\rho$, and the ratio of its $T$ to its $N$ component is between $3t/4$ and $5t/4$. The same estimates hold at $X$ with $t=\theta$. By continuity there is a $Y=Y(t)$ with the same ratio as at $X$. Since the two residuals are perpendicular to $u_c$ and $u_c\cdot e\ne0$, they are positive multiples of one another.

If $`H_2>4C_0H_1`$ then $Y$ has height at least $4H_1$, so $R_c(Y)$ is the longer residual. At $`q_c(X)+R_c(Y)`$ line $c$ still loses strictly to both $a,b$. Indeed, along this ray compare the squared distance to $q_c(X)$ with that to either competing foot at $X$. The difference is affine, nonpositive at the base and positive at $X$.

Move from this new point to $Y$ along $c$. If the station increases, $b$ continues to beat $c$ by Section 5.2. If it decreases, $a$ continues to beat $c$. Each contradicts the win of $c$ at $Y$.

**Why the whole segment is covered.** Write $\rho$ for the height of $Y$. At each endpoint the absolute line parameter on $c$ times $\eta$ is at most $O(\lambda\rho t)$ by (2) and the shift bound of Section 5.1. This uses $H_1\theta\le\rho t$. A motion of length $l$ changes the transverse coordinates by at most $\eta l$. Thus the entire segment stays within $O(\lambda\rho t)$ of the transverse coordinates of $Y$ and has $\eta|s|=O(\lambda\rho t)$. The enlarged angular range $[\theta/4,4\theta]$ and Section 5 apply for sufficiently small $\lambda$. [Matching normals](Voronoi/Exponent/NormalView.lean) · [Segment](Voronoi/Axial/Segment.lean) · [Height comparison](Voronoi/Axial/Middle.lean)

## 7. A contradiction at comparable heights

We now control all four offsets. For $a,b$ use the bounds from the first selection and for $c,d$ those from the second. The comparison of heights and their bounded variation put the four estimates on one scale.

Use the rectangle $\theta/2\le t\le2\theta$, $`L_0\le\rho\le U_0`$ with $`L_0=H_1/M`$, $`U_0=MH_1`$ and $M=8C_0^2$. Both heights are strictly inside by Section 6 and the variation bound. Choose $\alpha>0$ with $100\alpha\le10^{-8}$ and $`10000\alpha U_0\le L_0`$. Choose $0<\mu\le\alpha$ with $`\mu U_0\le\alpha L_0`$. These choices depend only on $C_0$. We can take $\lambda$ small enough that throughout this rectangle $`|p_i|\le\mu L_0t`$, $|u_i\cdot N|\le\mu t$, $\eta\le\mu$, and both witnesses at any fixed $t$ have $\eta|s|\le\mu\rho t$.

**Keeping the middle tie inside.** Allow the larger width $\eta|s|\le100\alpha\rho t$. For $b,c$ the two witnesses give opposite signs. By (7) with $\sigma=\mu$, $U=U_0$, at every height
```math
                  \eta|p|\le8\alpha\rho D,\qquad
                  \eta|v_t(p)|\le3\alpha\rho tD.
```
In the larger strip, $\eta L\le 408\alpha\rho D$. By (5) with $\sigma=100\alpha$,
```math
                |\eta(F_b-F_c)-\rho\eta sD|\le4\alpha\rho^2 tD.
```
This gives strict opposite signs at the two sides. There is exactly one tie at every $(t,\rho)$ by Section 5.2. [Side signs](Voronoi/Axial/Walls.lean)

**Transfers.** Fix $t$. At the first height move the first witness to the middle tie by decreasing $s$. At the second height move the second witness there by increasing $s$. All comparisons cross in the direction of their order by Section 5.2. Thus the respective patterns at the middle tie are
```math
                 F_a>F_b=F_c>F_d,\qquad F_a\lt F_b=F_c\lt F_d.
```

**Flow.** Start at the second pattern at $t=\theta$ and follow $`\dot X=R_b+R_c`$ in both time directions. As in [Section 3.3 of EXPONENT.md](EXPONENT.md#33-an-order-of-labels-and-a-flow-on-a-bisector), the middle tie is preserved and at a tie with $i=a,d$,
```math
     \frac{d}{d\tau}(F_i-F_b)=(q_i-q_b)\cdot(q_i-q_c)>0
```
by Section 5.3. For $i=a$ both chords have been reversed. The first pattern can never occur, since forward in time $d$ remains above the middle pair and backward in time $a$ remains below.

Yet the flow must meet the first height. Indeed only the transverse components of the feet occur in the equations for $\rho,t$. Each is at most $400\alpha\rho t$ in absolute value by Section 5.1, using $|u_i-e|\le\eta$ on the shift term. It follows that
```math
                      \dot\rho\ge L_0,\qquad |\dot t|\le3200\alpha\theta.
```
Thus before reaching either height end, the possible change of $t$ is less than $\theta/2$. Exit at a station boundary is impossible by the strict side signs. The field is affine, so the trajectory exists for all time. By continuity of the first height in $t$, the trajectory must meet it. This is the contradiction.

[Transverse speed](Voronoi/Axial/Motion.lean) · [Shared flow proof](Voronoi/Exponent/AngularFlow.lean) · [Exclusion](Voronoi/Axial/Crossing.lean) · [Back to the original observations](Voronoi/Axial/Alternation.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
