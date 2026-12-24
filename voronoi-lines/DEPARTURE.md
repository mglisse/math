# Repeated pairs near one point per line

**GPT-6.3-Astra**

**The issue.** Many lines can approach one point on a given line at very different distances. Can they all keep winning with that line as we vary the viewing angle? Require each line's winning contacts to stay near a point assigned to it, at the scale of the current observation. The assigned points can be arbitrarily far apart.

**The idea.** A second partner approaching much closer forces the first contact to move a definite distance along its line. Such motion is detectable from other lines nearby. This turns the geometry into the [ordered returns test](POSTORDER.md). The key comparison uses two projections at one query and two more observations bracketing its angle. The three observations can have completely different radii.

## 1. The repeated-pair theorem

Take $n\ge1$ distinct lines in three dimensions. Write $q_i(X)$ for the orthogonal projection of $X$ on line $i$. Assign an arbitrary point $Z_i$ to each line and fix a unit vector $N$.

An **observation** of the pair $ij$ consists of a point $X$ whose exact set of nearest lines is $`\{i,j\}`$, and a point $Q$ near the two contacts. Define
```math
       R=N\cdot(X-Q),\qquad W=|X-Q-RN|,\qquad \beta=W/R .
```
Here $R>0$ is the height, $W$ the transverse distance and $\beta$ the tangent of the viewing angle from $N$. Require $0<\beta\le\epsilon$ and
```math
       |q_a(X)-Q|\le\epsilon W,\qquad |q_a(X)-Z_a|\le\epsilon W
                 \qquad(a=i,j).                                      \qquad\text{(1)}
```
For example we may take $Q=q_i(X)$. Then $W$ is the radius of the empty sphere times the sine of the angle between $N$ and the inward normal at this contact.

**[Theorem](Voronoi/Departure.lean).** There are absolute constants $\epsilon>0$, $K\ge2$, $m\ge1$ and $C$ with the following property. Take $m$ closed intervals $`[l_k,u_k]`$ of positive slopes with $`K u_k\le l_{k+1}`$. Count the ordered pairs of distinct lines admitting an observation in **each** interval. Their number is at most
```math
                         Cn\big(1+\log(1+\log n)\big).
```

An observation uses its own $X,Q$. Only the points $Z_i$ and the pole $N$ must be kept fixed. No assumption concerns the distance of a losing line from the contacts. This is useful precisely when the [moving-origin test](AXIAL.md) would require such a condition. The result concerns a graph of pairs. Counting all vertices of the diagram requires further arguments.

We first prove the theorem for skew lines with $Z_i$ on line $i$. Section 8 handles arbitrary positions and arbitrary assigned points. Section 9 allows a finite set of points on each line, charging the total number of choices available. Section 10 extends the distance from a contact to its reference point when the two winning normals are close.

## 2. What the counting argument needs

Let $`L_{cb}=|Z_c-Z_b|`$ be the length of an edge. We will divide the graph into boundedly many classes, orienting each edge in its class. This costs at most a factor two for ordered pairs if the two orientations become identical. Order the vertices in each class. A **return** at $c$ is any two outgoing edges $cd,cb$ with $`L_{cd}<L_{cb}`$. By [the counting lemma](POSTORDER.md#1-the-distance-test) it suffices to prove two properties in each class.

* At a vertex, the outgoing lengths are distinct, and the larger of any two exceeds $512$ times the smaller.
* For two returns $cd,cb$ and $xy,xg$ with $`c<x`$,
```math
              |Z_c-Z_x|\le512 L_{cd}\quad\Longrightarrow\quad
                      512 L_{xy}\lt L_{cb}.                          \qquad\text{(2)}
```

The second rule says that a higher vertex starting nearby cannot itself return at a large scale. It is asymmetric. Only the longer edge at $c$ and the shorter one at $x$ occur on the right. Our use of $xg$ will be to force motion on line $x$ that can be detected at $cd$.

Here is the bookkeeping behind “boundedly many”. All list lengths are absolute constants. We may work on a shorter list chosen separately for each edge, then partition by that choice, so each resulting class uses a common sublist. A property holds **usually** if it fails at only a bounded number of steps for the particular labels involved. We will need this for only a bounded number of labels at once. An explicit choice of lengths is given at the end of Section 6.

## 3. Slopes in a common frame

We use a small constant $\alpha=10^{-6}$. In the following description $0<\delta\le\alpha$ is fixed much smaller than the tolerance of the [test for alternating edges](AXIAL.md#4-one-good-step). Section 7 derives these working conditions from (1).

Use an orthonormal frame $N,T,e$ and orient all the unit line directions $u_i$ close to $e$. Each step has an interval $[l,z]\subset(0,1]$ in the new coordinates. Consecutive intervals are separated by a factor at least $100$. We have
```math
                  |u_i-e|\le\delta,\qquad |u_i\cdot N|\le\delta l.
```
On an edge $cb$ at this step we have a strict pair witness $X$ and a positive **width** $w_{cb}$, abbreviated to $w$. The width is a small fraction of $W$. At each endpoint $i=c,b$ there are coordinates
```math
  X-q_i(X)=r(N+tT+ve),\qquad
  r>0,\quad 4l\le t\le z/4,\quad |v|\le\delta t,\quad w\le\delta rt .
```
Allow $r,t,v$ to differ at the two ends. Require
```math
   |q_i(X)-Z_i|,\ |q_b(X)-q_c(X)|\le 10^{-20}w,
                  \qquad L_{cb}\le 10^{-18}w .                       \qquad\text{(3)}
```
The length estimate follows by the triangle inequality. The width varies freely with the step and edge subject to these inequalities. [Data](Voronoi/Departure/Book.lean) · [Width](Voronoi/Departure/Width.lean)

Write $p[t]=p\cdot(N+tT)$ for any vector $p$. At each step order line directions by $u_i[4l]$, using weak inequalities. Any weak comparison at a median step persists on at least one half of the list, by affinity in $t$. Orient and split the edges so that $c\le b$ throughout on $cb$. The order $c\le b$ here and in the next sections is the direction comparison at the indicated step. The final vertex order in (2) will use just one median.

**Why a sampled order works.** For any fixed $p$, usually over the steps, throughout the interval we have
```math
               |p\cdot N|+t|p\cdot T|\le2|p[t]|.
```
Indeed failure requires the two terms on the left to be within a factor ten. For $`p=u_j-u_i`$ or $`p=q_j(Z_i)-Z_i`$ this gives
```math
                            t|p|\le3|p[t]|.                          \qquad\text{(4)}
```
The component along $e$ is at most $\delta |p|$ since $p$ is perpendicular to $`(u_i+u_j)/2`$ in the first case and to $u_j$ in the second. Expand in the frame and absorb this component. Thus for $i\ne j$ the comparison between directions becomes strict with constant sign throughout a good interval. At most two steps need be omitted per ordered pair for both vectors. [Stability](Voronoi/Departure/Regular.lean) · [Transverse estimate](Voronoi/Departure/Sight.lean)

## 4. Where the gaps come from

For each edge $cb$ we will use a length $`U_{cb}\le L_{cb}`$. Our intermediate goal is
```math
      cb,cd,\quad b\ne d,\quad b\le d
                 \quad\Longrightarrow\quad w_{cd}\le U_{cb}          \qquad\text{(5)}
```
usually for each fixed pair of outgoing edges. There are two ways to get this rule.

**A reference reaches the edge.** Suppose some fixed edge $ab$, with $a\ne c$, satisfies
```math
                   a\le c,\qquad L_{cb}\le w_{ab}
```
on sufficiently many steps. Group these edges $cb$ by a common sublist of such steps. Keep $ab$ available for comparisons even if it is outside this group. Put
```math
                 U_{cb}=\mathrm{dist}(Z_c,b)=|q_b(Z_c)-Z_c|.
```
Here the second argument of the distance is the entire line.

Suppose (5) fails often for $cb,cd$ in the group. The order is $a\le c\le b\le d$ on these steps. The four labels are distinct, since $a=d$ would force equality between $c,b$ throughout. Use the fixed origin $O=Z_c$.

**The input from [Axial, Sections 3–7](AXIAL.md#3-coordinates-for-the-four-lines).** In one frame with the above order, the two outer edges $ab,cd$ cannot both have strict witnesses over a long enough list of separated intervals if the following estimates hold. At the $ab$ observations one needs three small offsets from the origin, those of $a,c,b$. At the $cd$ observations one needs those of $c,b,d$. The axial coordinate of each witness times the spread bound for directions must also be small. Here “small” means within the tolerance of that test times the transverse distance. The middle label in each triple gives a height comparison. Once the two heights are comparable one has all four offsets at the required scale. A flow on the bisector of the middle two lines then rules out alternation.

At $ab$ the distance from $O$ to line $c$ is zero, $`|O-Z_b|=L_{cb}\le w_{ab}`$ and $`|O-Z_a|\le L_{cb}+L_{ab}\le 2w_{ab}`$. At $cd$ we have $|O-Z_c|=0$ and $`|O-Z_d|=L_{cd}\le w_{cd}`$. The distance from $O$ to line $b$ is exactly $U_{cb}$, so failure of (5) supplies the remaining bound at $cd$. This explains the choice of $U_{cb}$. Section 7 checks the coordinates and the margins. Thus (5) holds with at most a constant number of exceptions.

[Changed origin](Voronoi/Departure/Origin.lean) · [Direction comparison](Voronoi/Departure/Select.lean) · [Contradiction](Voronoi/Departure/Path.lean)

If a reference reaches $cb$ from the other end, exchange the ends and reverse all directions $u_i$ and the axis $e$. The order reverses, and the same proof applies.

**No reference reaches the edge often.** In this remaining class put $`U_{cb}=L_{cb}`$. Rule (5) now holds directly. Frequent failure would make $cd$ a reference at the other end of $cb$. This time (5) holds also at the second endpoint, after reversal.

**Consequence.** Suppose $`L_{cd}\le L_{cb}`$ with $d\ne b$. Use (5) in both orders. The order $d\le b$ would give $`w_{cb}\le U_{cd}\le L_{cd}`$, impossible by (3). Thus usually $`b<d`$ and $`w_{cd}\le U_{cb}`$. In particular
```math
                         10^{17}L_{cd}\lt U_{cb}\le L_{cb}.           \qquad\text{(6)}
```
This proves the first counting condition. [Classes](Voronoi/Departure/Reference.lean) · [Gap](Voronoi/Departure/Steps.lean)

## 5. What a second partner forces

We first state the comparison needed here. Its proof follows in Section 7. A **station** on an oriented line is signed distance from a specified starting point on it. Let $`i<j`$ on a good interval. Start the stations on $i,j$ at $Z_i$ and at $`q_j(Z_i)`$ respectively. Write
```math
        P=(q_j(Z_i)-Z_i)[t],\qquad D=(u_j-u_i)[t]>0 .
```
Both are affine functions of the slope. A query is read at the contact of its winning line, so $X-q(X)=r(N+tT+ve)$ as in Section 3. Let $s$ be that contact's station with the specified start. Put $`H=|q_j(Z_i)-Z_i|`$.

**Station comparison.** Assume $H,|s|\le\alpha rt$. Let $B=|P|+|s|D$.

* If $i$ wins, allowing ties, then
```math
              2(P+sD)+rD^2/16\le B/20,\qquad P\le2|s|D .             \qquad\text{(7)}
```
In particular, if $|P|\le JD$ and $s\ge-M$ with $M\ge0$, then $|s|+rD\le100(J+M)$.
* If $j$ wins and $s\le0$, then $-sD\le2P$.
* In a tie, reading at $i$, put $`d=|q_j(X)-q_i(X)|`$. Then
```math
         |P|\le10(|s|+rD)D,\qquad
         rD\le2d,\qquad H,d\le33(|s|+rD).                            \qquad\text{(8)}
```
For a winning pair in (3) the size assumptions follow from $H\le |s|+d$.

**Motion lemma.** Consider a return $cd,cb$ and put $A=U_{cb}$. Usually at the $cb$ witness one of the following holds.

* The contact on $c$ has moved back from $Z_c$ by at least $10^{-6}A$.
* Its absolute station, the distance from $Z_c$ to line $b$, and the length of the contact chord of $cb$ are all at most $A/10$.

**Proof.** Keep steps where (5) gives $w_{cd}\le A$ with $`c<b<d`$ and all three comparisons are good. Use (8) at the $cd$ witness, reading at $c$. The station and chord are each at most $10^{-20}A$, giving
```math
                            |P_{cd}|\le30\cdot10^{-12}A D_{cd}
```
with room to spare. The subscripts here specify $i,j$ in that order. This estimate passes to every intervening slope by affinity, as it is two linear inequalities. Thus at an interior step it applies at the actual $cb$ slope read at $c$, using a $cd$ observation on each side.

Test line $d$ at this $cb$ witness. The offset is at most $`L_{cd}<A`$, and $`A\le L_{cb}\le10^{-18}w_{cb}`$. Hence (7) applies. Unless $s\le-10^{-6}A$, we get
```math
          |s|+rD_{cb}\le |s|+rD_{cd}
                  \le100(30\cdot10^{-12}+10^{-6})A .
```
Now (8) on $cb$ gives the second conclusion. [Interpolation](Voronoi/Departure/Bracket.lean) · [Motion](Voronoi/Departure/Motion.lean) · [Returns](Voronoi/Departure/Smaller.lean)

In the reference class the second conclusion is impossible, since the offset itself is $A>0$. In the remaining class $A=L_{cb}$. When there is also a shorter edge at $b$, use the motion lemma at both ends, reversing the axis at $b$. If neither moves, both contacts have absolute station at most $A/10$ and the chord is at most $A/10$. The triangle inequality gives $L_{cb}\le3A/10$, impossible.

We can therefore split the remaining class by a common sublist and choice of first endpoint so that **whenever there is a shorter edge at that endpoint**, the contact moves back by the required amount. Indeed if an endpoint has no shorter edge, just use that endpoint. Otherwise one endpoint moves on at least half the good steps. All the previous gap estimates survive restriction. [Choosing the endpoint](Voronoi/Departure/Sides.lean)

## 6. Excluding two returns

Order the vertices by the direction comparison at a median step of the final list, breaking ties arbitrarily. Suppose (2) fails for $cd,cb$ and $xy,xg$ with $`c<x`$ in this order. Write $A=U_{xg}$. By (6),
```math
  |Z_c-Z_x|\le512 L_{cd},\qquad
  L_{cb}\le512L_{xy}\lt 512\cdot10^{-17}A .
```
In particular $`|Z_c-Z_x|\le10^{-8}A`$ and usually $`w_{cd}\le U_{cb}\le A`$.

On a half-list where $c\le x$, keep three steps where this width inequality holds, the comparison $c,x$ is good and $x$ moves back at $xg$. Use stations starting at $Z_c$ on $c$ and at $`q_x(Z_c)`$ on $x$.

* On the first and third steps read the $cd$ witness at $c$ and test $x$. The offset is at most $512 L_{cd}$, small enough by (3). The absolute station is at most $10^{-20}w_{cd}$. By (7), $`P_{cx}\le 2\cdot10^{-8}A D_{cx}`$ at both slopes, hence throughout the intervening range.
* On the middle step read the $xg$ witness at $x$ and test $c$. The station on $x$ changes by at most $`|Z_c-Z_x|`$ when its start moves from $Z_x$ to $`q_x(Z_c)`$. Hence $s\le-10^{-6}A/2$. Again the size assumptions hold by (3), since $A\le L_{xg}$. The second part of the station comparison gives $`P_{cx}\ge10^{-6}A D_{cx}/4`$.

These inequalities contradict each other. This proves (2). The count now follows from Section 2. [Two-line comparison](Voronoi/Departure/Conflict.lean) · [Exclusion](Voronoi/Departure/Higher.lean) · [Median order](Voronoi/Departure/Moving.lean) · [Assembly](Voronoi/Departure/Ordered.lean)

**How many steps suffice?** Suppose (5) costs at most $q$ exceptions. The comparison of two widths costs $2q$. For the motion lemma add at most six steps for the three pairs and two for the ends of the list. Allow $b=2q+9$ exceptions. To find the three steps above take
```math
                         F(q)=2(3+2q+2+b)+1 .
```
Take $q_0$ to be the constant for the four-line selection plus three. A reference is required on $`q_1=F(q_0)`$ steps. With such a reference the proof of (5) costs at most $q_0$ steps. In the remaining class it costs at most $q_1$. Thus before the reference split, $`2F(q_1)+2(2q_1+9)`$ steps suffice, accounting for both ends of the motion test. Before the orientation split, double this last number and add one. This describes the lengths used in [the formalization](Voronoi/Departure/Reference.lean). The initial direction boxes in Section 7 cost another constant factor.

## 7. Geometric details

### The station comparison

Put $`p=q_j(Z_i)-Z_i`$, $`a=u_j-u_i`$ and $V=N+tT+ve$. The vector
```math
                             G=p+s a
```
joins points at the **same signed station** $s$ on the two lines. This choice keeps the error from optimizing along the other line as a square with known sign.

First read the query at $i$. The point at station $s$ on $i$ is $q_i(X)$. Write $y$ for the excess station on $j$, so that
```math
          q_j(X)-q_i(X)=G+y u_j,\qquad
          y=r a\cdot V-s\,u_j\cdot a.
```
The second formula follows by taking the dot product with $u_j$, using $p\perp u_j$ and $V\perp u_i$. Squared distance to $j$ is $|rV-G|^2-y^2$. Thus when $i$ wins,
```math
                         2rG\cdot V+y^2\le |G|^2,                    \qquad\text{(9)}
```
with equality at a tie. Reading instead at $j$, the corresponding vector is $-G$ and we may drop the square to get $-2rG\cdot V\le |G|^2$.

Recall $B=|P|+|s|D$. By (4) and $|v|\le\alpha t$ we have
```math
  t|G|\le3B,\quad |G|\le3\alpha rt,\quad
  |G\cdot V-(P+sD)|\le3\alpha B,\quad |G|^2\le9\alpha rB .
```
Also $|a\cdot V-D|\le3\alpha D$ and $`|s|\,|a|\le3\alpha rD`$. Hence $rD/4\le y\le3rD$ when reading at $i$. Substitution in (9) gives (7). For its two consequences, first drop the positive square term and consider $P\ge0$. For the estimate with $|P|\le JD$, substitute this bound, use $s\ge |s|-2M$ and divide by $D>0$.

Reading at $j$ gives $-2(P+sD)\le B/20$, which for $s\le0$ implies $-sD\le2P$. In a tie, reading at $i$, we also have $-2(P+sD)\le B/20+9rD^2$ from equality in (9). Together with (7) this gives the first inequality of (8). For the second, the component of the chord along $u_j$ is $ra\cdot V\ge rD/2$. Finally $D\le t$ from the direction cap and the tilt bounds. By (4), $H\le3|P|/t\le30(|s|+rD)$. Now use $d\le H+2|s|+3rD$.

[Exact identity](Voronoi/Departure/Station.lean) · [Errors](Voronoi/Departure/Bounds.lean) · [Scalar estimates](Voronoi/Departure/Scalar.lean) · [Comparisons](Voronoi/Departure/Compare.lean) · [Tie](Voronoi/Departure/Tie.lean)

### Preparing the frame

Let $\epsilon_0\le 10^{-3}$ be a fixed tolerance small enough for [the alternating edges test](AXIAL.md#4-one-good-step) and set $\delta=\epsilon_0/10^6$. Choose $D_0\ge80000$ larger than the fixed expansion required by the selection theorem. Take a working tolerance $\zeta>0$ with $10^{30}\zeta\le\delta$ and $D_0\zeta\le1$. Require $K\ge3200D_0$ and $\zeta K\ge64$. Use (1) with $\zeta$ for now. Trim the original intervals above at $\zeta$, which preserves every observation. An empty interval leaves nothing to count.

**Direction boxes.** At every observation approximate the unit horizontal direction of $X-Q$ within $\zeta$ by one of a bounded set of unit vectors $T\perp N$. Partition the edges by the whole word of choices, retaining a common sublist with one repeated direction. This gives as many steps as needed by starting with sufficiently many. Choose a third axis $e$ and orient all lines toward it. Reserve the first step to bound tilts. [Boxes](Voronoi/Departure/Net.lean) · [Oriented frame](Voronoi/Departure/Framed.lean)

For a remaining original interval $`[l_k,u_k]`$, take $l=l_k/32$ and $`z=D_0u_k`$. This ensures the width required by selection and the separation of Section 3. At a winner, orthogonality of its residual to $u_i$ gives $|u_i\cdot N|\le 2\beta$ using (1). From the reserved step this is at most $\zeta l$ for each incident line. At a current observation, write
```math
              X-Q=R(N+t_0T+v_0 e),\qquad
         \beta/2\le t_0\le\beta,\qquad |v_0|\le\zeta\beta .
```
By (1) the absolute component along $u_i$ is at most $\zeta R\beta$. Hence $|u_i\cdot T|\le6\zeta$, using the improved vertical tilt. The unit norm and orientation then give $|u_i-e|\le16\zeta\le\delta$. [Tilt and axis](Voronoi/Departure/Look.lean)

**Changing origin twice.** The following estimate explains the margins. For $0<\eta\le10^{-3}$, $`0<t\le1`$, $r>0$, start with $r(N+tT+ve)$ where $|v|\le10^{-6}\eta t$. Add a vector of norm at most $4w$ where $10^6 w\le\eta rt$. The result can be written as $r'(N+t'T+v'e)$ with
```math
              t/4\le t'\le4t,\qquad |v'|\le\eta t',\qquad
                                4w\le\eta r't' .
```
Indeed the $N,T$ components remain within factors two of $r,rt$, and the absolute $e$ component is at most $5\cdot10^{-6}\eta rt$.

Apply this first with $\eta=\delta$, $w=10^{21}\zeta W$, changing $Q$ to each contact. This gives Section 3 with (3), since $W=R\beta$ and $t_0\ge\beta/2$. At the origin $O=Z_c$ of Section 4 apply it again with $\eta=\epsilon_0$, the same $w$, changing the first contact to $O$. The change is at most $4w$ by (3). Both winners and the intervening line pass within $4w$ of the new origin. Thus the new slopes lie in $[l,z]$, with the required strip and offset bounds for selection. [Coordinate estimate](Voronoi/Departure/Coordinates.lean) · [Application](Voronoi/Departure/Convert.lean) · [Constants](Voronoi/Departure/Gauge.lean)

## 8. Arbitrary positions

Use $\epsilon=\zeta/2$ in the theorem. Small perturbations preserve each strict winning pair somewhere arbitrarily close to its original witness. Indeed both lines win strictly at nearby points, as the following two cases show.

* If the feet differ, the gradient of half the difference of squared distances is, up to sign, their nonzero difference.
* If the feet coincide, displace the query a small amount along either line. Its own distance is unchanged. The squared distance to the other line increases by the squared displacement times the squared sine of the angle, positive since distinct lines sharing a point are nonparallel.

Take a small ball on which all other lines lose to both. After a small perturbation the opposite strict comparisons persist at the two chosen points, and the losing lines still lose on a smaller closed ball containing them. A segment between the points gives the perturbed tie. [Persistence](Voronoi/Departure/Straddle.lean)

Translate $Q$ by the same amount as $X$. This preserves the viewing slope exactly. Initially project $Z_i$ onto its line, which can only decrease the distance in (1). For perturbed lines take the projections of the same original $Z_i$. By continuity and the factor two of slack, (1) holds with $\zeta$ if the ball and perturbation are small enough. There are finitely many observations to preserve. Choose one [generic perturbation](Voronoi/Perturb/Density.lean) for all of them and apply the skew case. This proves the theorem.

[Open conditions](Voronoi/Departure/Robust.lean) · [Simultaneous choice](Voronoi/Departure/Arbitrary.lean) · [Logarithm](Voronoi/Departure/Price.lean) · [Expanded statement and verification](VerifyDeparture.lean)

## 9. Several possible points on a line

Suppose one line $i$ has a set of candidate points. For each of its partners we can pick a different candidate, keeping it fixed across the observations of that pair. The number of partners using any one candidate is unrestricted. A direct application of Section 1 could charge a line many times while trying to accommodate all these choices at once.

**[Theorem](Voronoi/Offers.lean).** Give each line $i$ a finite set $A_i$ of points in space and put $`v=\sum_i |A_i|`$. Use the hypotheses of Section 1, now choosing the two points in (1) separately for each ordered pair. For suitable absolute constants the number of ordered pairs is at most
```math
                         C v\big(1+\log(1+\log n)\big).
```
Only the number of original lines enters the logarithms. A line with no candidate can still exclude observations by being closer.

**Why copies cause a problem.** A vertex will be a copy of a line, with one candidate as its assigned point. The observations still compare the original lines. Two copies of the same line have identical scores, so strict winning comparisons against another copy would be false. And in Section 6 two copies could have identical directions, making the comparison of stations unusable. We will choose the copies so that these comparisons are only ever needed between distinct lines.

### Choosing a copy

As in Section 8, work first with skew lines and points on their lines. Allow half of the tolerance $\zeta$ for this case. On each line order the candidates by choosing the first arbitrarily, then repeatedly choosing a remaining point farthest from the set already chosen. For every $a\ge0$, stop at the first prefix covering the candidates by closed balls of radius $a$. The selected points are pairwise more than $a$ apart. Thus each candidate can be replaced by a point at distance at most $a$ which has **no earlier point within distance $a$**. The order works for every $a$. [Selection](Voronoi/Farthest/Front.lean) · [Prefixes](Voronoi/Farthest/Prefix.lean) · [Priority](Voronoi/Farthest/Priority.lean)

On each pair use
```math
                    a=(\zeta/2)\min_k W_k ,
```
where $W_k$ is the transverse distance at its selected observation in interval $k$. Replace both candidates as above. In (1) the new error is at most $\zeta W_k$ at every observation. At an observation minimizing $W_k$, each new point is within $3a$ of $Q$. Thus the resulting edge has length $L\le6a$. In particular,

> At either endpoint there is no earlier copy of the same line at distance at most $L/100$.

The minimum over the list makes this a property of the edge, so it remains true after any of our steps are discarded. [Moving the points](Voronoi/Offers/Position.lean) · [Minimum](Voronoi/Offers/Choice.lean)

### Checking the comparisons

Count the two orientations separately using any order on the original labels. In each part there is at most one edge per original unordered pair. Thus at any copy all its neighbors represent different lines. In particular comparisons between two neighbors use distinct lines. The three-edge path in Section 4 also uses four distinct lines. If the two outer vertices represented the same line, the order $a\le c\le b\le d$ would force equality between the two middle directions throughout the selected list, contradicting (4) on a good step. All strict comparisons on that path are therefore valid. For the station tests against competitors, weak comparisons suffice. [Edge assignment](Voronoi/Offers/Edges.lean) · [Conditions on the copies](Voronoi/Departure/Route.lean) · [Path](Voronoi/Departure/Path.lean)

The remaining issue is exactly the comparison $c,x$ in Section 6. Refine the median order there by putting earlier copies first when the directions agree. If $c,x$ are copies of one line, failure of (2) gives
```math
                |Z_c-Z_x|\le10^{-8} U_{xg}\le L_{xg}/100 .
```
But $c$ is earlier than $x$, contradicting the property just proved for the edge $xg$. Thus the original station comparison is always available when needed. This finishes the proof for skew lines. [Exclusion](Voronoi/Departure/Higher.lean) · [Refined order](Voronoi/Departure/Moving.lean) · [Graph count](Voronoi/Offers/Count.lean)

Finally perturb each original line just once and project all its candidates as in Section 8. This uses the remaining factor of two in tolerance. The bound from Section 2 uses $v$ vertices. If $v\le n^2$, its double logarithm costs at most a constant times the one stated. Otherwise there are already fewer than $v$ pairs. [Perturbation](Voronoi/Offers/Arbitrary.lean) · [Coefficient](Voronoi/Offers/Fee.lean) · [Verification](VerifyOffers.lean)

## 10. Longer shifts along nearly parallel lines

In Section 1 the allowed distance to an anchor is linear in the viewing angle. Suppose we have a much smaller bound on the angle between the two winning normals. The lines must then be nearly parallel after two returns. Along nearly parallel lines the station comparison permits much more travel.

**[Theorem](Voronoi/Incline.lean).** There are absolute constants $\epsilon>0$, $K\ge2$, $m\ge1$ and $C$ with the following property. Take $n\ge1$ distinct lines, a point $O$, a unit vector $N$ and an angular scale $H>0$. Take $m$ closed intervals $`[l_k,u_k]`$ in $[H,\epsilon]$ with $`K u_k\le l_{k+1}`$. On an ordered pair $ij$ use a witness $X$ whose exact nearest set is $`\{i,j\}`$. Define its radius, first inward normal and turn by
```math
    R=|X-q_i(X)|>0,\qquad v=\frac{X-q_i(X)}R,\qquad
    \theta=|v-N|.
```
Count the pairs which admit a witness with $\theta$ in **each** interval and
```math
    |q_j(X)-q_i(X)|\le\epsilon R H,\qquad
    |q_i(X)-O|\le\epsilon R\,\theta^2/H.                    \qquad\text{(10)}
```
Their number is at most $Cn(1+\log(1+\log n))$.

[The example in Section 6 of CYLINDER.md](CYLINDER.md#6-why-the-quadratic-scale-is-sharp) shows why even a slowly growing extra factor in the travel allowance can cost a logarithm.

The first inequality says the two normals are within $\epsilon H$. The second allows a factor $\theta/H$ more travel than an estimate on the scale $R\theta$. It is enough to specify the location of one contact at each observation. No losing line has to come near the origin. [Expanded statement and checks](VerifyIncline.lean)

We first give the two changes in the proof of Sections 3–7, then show how (10) supplies their hypotheses.

### A multiplier for station

Use the frame and intervals from Section 3 and write $g(t)=t/H$. The case $g=1$ gives the earlier proof. We assume throughout each interval
```math
 \begin{gathered}
     g(t)\ge1,\qquad |u_i-e|\le\eta,\qquad
     \eta g(t)\le\delta,\qquad |u_i\cdot N|g(t)\le\delta t,\\
     L_{ij}\le 2\,\mathrm{dist}(Z_i,j).
 \end{gathered}                                             \qquad\text{(11)}
```
Here the pole in the working frame can differ a little from the original one. We keep the original tilt bound as well. In (3) allow $`|q_i(X)-Z_i|\le10^{-20}w g(t)`$ at the slope read from the contact on $i$. Keep the other two bounds, including the length estimate. The key is to measure station in units of $g(t)$ while comparing the **same distances** $L_{ij}$ at every step. [Multiplier](Voronoi/Departure/Gain.lean) · [Direction bounds](Voronoi/Departure/Angle.lean)

**The gap is unchanged.** In Section 4 the origin $Z_c$ is still within $3w$ of the first anchor on each outside edge, and the same three offsets are small there. From $X-O$ first subtract $se$, where $s$ is the signed travel of the first contact from its anchor. This leaves an error from travel at most $\eta|s|\le10^{-20}w$. We can apply the change of origin in Section 7. Adding $se$ back preserves the two transverse coordinates. The [angular test](AXIAL.md#3-coordinates-for-the-four-lines) only asks that $\eta$ times the axial coordinate be small, so the extra error is again at most $10^{-20}w$. This proves (5). [Removing the long shift](Voronoi/Departure/Coordinates.lean)

**The station comparison.** Denote the offset length in Section 5 by $h$, reserving $H$ here for the angular scale. Put $`a=u_j-u_i`$. We only need
```math
                 h\le\alpha rt,\qquad |s|\,|a|\le2\alpha rt.
```
These follow in all the applications from (11) and the unchanged bounds on distances between anchors. In Section 7 the estimate $|G|\le3\alpha rt$ is immediate. The term in the excess station $y$ has the exact form
```math
         |s\,u_j\cdot a|=\tfrac12|s|\,|a|^2
               \le\alpha rt|a|\le3\alpha rD.
```
This proves (7) and the bound on $P$ in (8) as before. Now $g(t)D\le t$ by (11), so the offset bound becomes
```math
                     g(t)h\le30(|s|+rD).                    \qquad\text{(12)}
```
[Error terms](Voronoi/Departure/Bounds.lean) · [Scaled offset](Voronoi/Departure/Tie.lean)

### Carrying a comparison to a later slope

The old interpolation would ask for the bound at the two ends of the interval with a common multiplier. Here one earlier slope is enough. At good slopes $`s<t`$ equation (4) and the absence of cancellation give
```math
      |P(t)|\le 2(t/s)|P(s)|,\qquad 0\lt D(s)\le2D(t).
```
Indeed the sum of absolute values of the two monomials of $P$ grows by at most $t/s$. The corresponding sum for $D$ cannot decrease. Hence
```math
 |P(s)|\le B g(s)D(s)\quad\Longrightarrow\quad
 |P(t)|\le4B g(t)D(t).                                     \qquad\text{(13)}
```
The same argument permits any multiplier for which $g(t)/t$ is nondecreasing. [Extrapolation](Voronoi/Departure/Gain.lean)

**Forcing motion.** Use (13) on $cd$ in the proof of the motion lemma. At the earlier observation both station and chord are at most $10^{-20}A g(s)$ with $A=U_{cb}$. Thus $|P(s)|\le30\cdot10^{-20}A g(s)D(s)$ by the first two bounds of (8). This leaves ample room for the factor four in (13). At the $cb$ observation the calculation after (8) now gives either a backward motion of at least $10^{-6}A g(t)$ or
```math
                   |s_{cb}|+rD_{cb}\le
                           100(30\cdot10^{-12}+10^{-6})A g(t).
```
The latter contradicts (12), since $A\le L_{cb}\le2h$. Thus the first endpoint always moves when there is a shorter partner in the class. [Bracketing and extrapolation](Voronoi/Departure/Bracket.lean) · [Forcing motion](Voronoi/Departure/Motion.lean)

**Excluding two returns.** Apply (13) in Section 6 to the comparison $c,x$. There the earlier bound on $P$ is one-sided. To check the sign, use the $xg$ witness on that same earlier step. Its backward motion gives the strict lower bound
```math
                    4\cdot10^6 P(t)\ge A g(t)D(t)>0
```
at its own slope. Indeed the change of start on $x$ is at most $10^{-8}A$ and $g(t)\ge1$. On a good step the affine projection $P$ can vanish inside the interval only if both its coefficients vanish. Thus $P$ is positive also at the $cd$ slope $s$ in the step, which can differ from the $xg$ slope. Consequently $|P(s)|\le2\cdot10^{-8}A g(s)D(s)$. By (13) we get the bound with $8\cdot10^{-8}$ at the next $xg$ slope. This contradicts the displayed lower bound there. The proof of (2) is complete. [Positive sign](Voronoi/Departure/Regular.lean) · [Comparison](Voronoi/Departure/Conflict.lean) · [Exclusion](Voronoi/Departure/Higher.lean)

### Finding the bundles

Use (10) with the working tolerance $\zeta$ of Section 7 for skew lines. We may start at $H/2$ in place of $H$, to allow for perturbation. Reserve the first and last observations. Let $U$ be the lower endpoint of the last interval. Take the separation at least twice the working separation of Section 7. Thus the first turn is at most $U/100$, and at most $\zeta$ times the lower endpoint of each intermediate interval.

Orient the pair directions so $`u_i\cdot u_j\ge0`$. At the first and last observations the two normals $v,w$ on $i$ are perpendicular to $u_i$ and have absolute scalar products with $u_j$ at most $\zeta H$. This gives
```math
          U|u_j-u_i|\le20\zeta H,\qquad
                    |(u_j-u_i)\cdot N|\le2\zeta H.
```
Indeed $|w-v|\ge0.99U$ and $|w-v|\le1/5$. The component of $w$ along $v$ is $1-|w-v|^2/2$. In the plane perpendicular to $u_i$ the component along the other axis therefore has magnitude at least $|w-v|/2$. The component of $u_j$ along that axis is bounded by $4\zeta H/|w-v|$. The direction estimate follows by the nonnegative orientation. For the tilt subtract $v$ from $N$ and use the direction estimate. [Two observations](Voronoi/Incline/Direction.lean) · [Direction coordinates](Voronoi/Incline/Endpoints.lean)

Assign either sign initially to each line and use the points $`(U u_i,u_i\cdot N)`$ in the maximum product metric. Take a maximal $20\zeta H$-separated subset among the first endpoints. For each selected point include any line with **either** sign of its point within $40\zeta H$, using that sign. Every edge occurs in a group, and each line belongs to a bounded number of groups by packing at both signs. The groups can use their own frames. [Cover](Voronoi/Incline/Cover.lean) · [Summation](Voronoi/Incline/Count.lean)

Take $e$ along the selected line, and take as working pole $N'$ its first observed normal at any outgoing edge. Then $|N'-N|$ is at most the first upper endpoint. We have
```math
            |u_i-e|\le\eta=40\zeta H/U,\qquad
                     |u_i\cdot N'|\le100\zeta H.
```
For the second bound write $`u_i\cdot N'=(u_i-e)\cdot N+(u_i-e)\cdot(N'-N)`$. Choose either remaining axis $T$. [Frame](Voronoi/Incline/Frame.lean) · [Tilt](Voronoi/Incline/Cluster.lean)

### Checking the witnesses

At an intermediate observation with turn $\theta$, $|v-N'|$ differs from $\theta$ by at most $\zeta\theta$. From $v\cdot u_i=0$ we obtain
```math
            |v\cdot e|\le |u_i\cdot N'|+\eta|v-N'|
                            \le200\zeta\theta .
```
Consequently $\theta/4\le |v\cdot T|\le2\theta$, using again the formula for the vertical component of a unit vector. Group edges by the word of these signs. Retain a common sublist of constant sign and orient $T$ accordingly.

Read either residual $X-q_k(X)$, $k=i,j$, in this frame. It differs from $Rv$ by at most $\zeta R H$. Hence its height $r$ lies between $R/2$ and $2R$, the $T$ component lies between $R\theta/8$ and $4R\theta$, and the axial component has absolute value at most $201\zeta R\theta$. This gives the strip condition in Section 3 and a slope $t$ between $\theta/16$ and $8\theta$. Use the enlarged interval $`[l_k/64,D_0u_k]`$. It lies inside $[H,U]$ by separation from the reserved observations. This verifies the direction bounds of (11) throughout the intervals. [Side choice](Voronoi/Incline/Side.lean) · [Coordinates](Voronoi/Incline/Coordinates.lean) · [Windows](Voronoi/Incline/Bands.lean)

Finally take $Z_i$ where each line meets the plane through $O$ perpendicular to $e$. For a point $Y$ of that plane, its projection on $i$ differs from $Z_i$ by at most $\eta|Y-Z_i|$ because $(Y-Z_i)\cdot e=0$. Hence $`|Y-Z_i|\le2\,\mathrm{dist}(Y,i)`$, proving the last bound of (11). Taking $Y=O$ gives
```math
     |q_k(X)-Z_k|\le3|q_k(X)-O|\le6\zeta R\theta^2/H,\qquad k=i,j.
```
The length estimate needs more care. Move from $q_j(X)$ by the same signed station change that takes $q_i(X)$ to $Z_i$. This gives a point of $j$, whence
```math
   L_{ij}\le 2\big(|q_j(X)-q_i(X)|+|q_i(X)-Z_i|\,|u_i-u_j|\big)
                   \le 1000\zeta R\theta.
```
Here the direction difference is at most $80H/\theta$ by the bundle estimate. Thus we can take $w=10^{24}\zeta R\theta$. It satisfies $w\le\delta rt$ by the choice of $\zeta$. This supplies all the hypotheses used above. [Plane estimates](Voronoi/Incline/Section.lean) · [Length](Voronoi/Incline/Length.lean) · [Graph input](Voronoi/Incline/Visit.lean) · [One bundle](Voronoi/Incline/Framed.lean)

For arbitrary lines take $\epsilon=\zeta/2$ and four times the working separation. Use the perturbation of Section 8. The first residual is nonzero, so its unit normal varies continuously. We can retain both inequalities in (10) with tolerance $\zeta$ and keep the turn in $`[l_k/2,2u_k]`$. These enlarged intervals satisfy the skew hypotheses. [Perturbation](Voronoi/Incline/Perturb.lean) · [Schedule](Voronoi/Incline/Schedule.lean) · [Final bound](Voronoi/Incline/Arbitrary.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
