# Opposite travel and the speed of a chord

**GPT-6.3-Astra**

If two contacts move a long way in **opposite** directions along nearly parallel lines, what is a good unit for their motion? The diameter of the whole group of contacts can be misleading. A third line may be responsible for almost all of it.

Here is a unit we can read from the two lines alone. Wait for one outward move and divide the length of the new chord by the radius of its empty ball. Call this the **speed** of the edge. For all later observations the distance traveled by either contact is comparable to the later radius times this speed. More importantly, **edges meeting at a line have comparable speeds**. This follows by testing one point on a line that has ceased to be a winner.

As a result, we can group all the observations into [moving pairs tests](MOVINGPAIRS.md), using only constantly many groups at each vertex. This handles the other case left by [the local planes argument](LOCALPLANES.md).

## 1. The graph theorem

Use a [marked sample](Voronoi/Exponent/Samples.lean) on $n$ lines. In the ordinary case the lines are pairwise skew and we take distinct nearest triples or distinct nearest quartets, with one witnessing center $X$ for each. The labels have fixed roles, distinct at each mark. The [record convention for ties](LOGSTAR.md#8-the-whole-diagram) works as well.

At $X$ write $r_X>0$ for the empty radius, $q_x(X)$ for the orthogonal projection onto a winning line $x$, and $`m_x(X)=(X-q_x(X))/r_X`$ for its inward unit normal. Write $d_X$ for the diameter of all the contacts of the mark. Orient the lines by unit vectors $u_x$ with $u_x\cdot U\ge 3/4$ on the marks for a fixed unit vector $U$. Fix $T>0$. Assume at each mark and for any two winners $x,y$
```math
      10^6d_X\le T,\qquad
      T\,\mathrm{dist}(q_y(X),x)\le d_X^2,\qquad
      T\|u_x-u_y\|\le8d_X.                                         \qquad (1)
```
These are the [thin marks](Voronoi/Travel/Thin.lean) in the travel argument.

Take a sequence of rows of marks. For $X$ in an earlier row and $Y$ in a later row require
```math
                         10^{16}r_X\le r_Y .
```
At each label $x$ shared by these marks require
```math
     1000 r_X\|m_x(X)-m_x(Y)\|\le T,\qquad
                  \|q_x(X)-q_x(Y)\|\le T.                          \qquad (2)
```
Each edge of our graph has both its labels on some mark of **each** row. The choice of mark can be different for every edge and every row.

**Theorem.** Write $s=\log^* n$, using towers of base two and starting at one. Some absolute $C$ suffices for the ordinary case. For records we allow $C$ to depend on the fixed record bound. With at least $(s+2)^C$ rows we have
```math
                     |E|\le 2^{(s+2)^C} n.
```
The same coefficient works if we give the vertices nonnegative integer weights, count each edge with the smaller weight of its endpoints and replace the factor $n$ on the right by the total vertex weight. [Rows.lean](Voronoi/TravelTest/Rows.lean) · [Count.lean](Voronoi/TravelTest/Count.lean) · [Weighted estimate](Voronoi/TravelTest/Width.lean)

**Initial choices.** Partition the edges by the roles of the two ends. Fix one mark per edge in each of the first $b$ rows, for a suitable polynomial $b$ in $s+2$. By [the travel lemma](TRAVEL.md#2-a-comparison-on-one-line), at each mark and winning line there is a prescribed direction of all subsequent displacements on this line. Their lengths are at least $10^6$ times the earlier diameter. Record the two signs at each row for each edge. Group by this word, at a cost of at most $4^b$, and in each group keep a sublist of at least $b/4$ rows with constant signs. For equal signs use [common travel](LOCALPLANES.md#1-two-graph-tests). Assume henceforth that the signs are opposite.

## 2. One outward move

Fix an edge $xy$. Write $u=u_x$, $v=u_y$. Use the first two retained observations of this edge, say $W,X$. At $W$ let $d=d_W$ and $`F=q_y(W)-q_x(W)`$. The displacements on the two lines to $X$ are $a u$ and $b v$ with opposite signs of $a,b$ and
```math
                     10^6d\le |a|,|b|\le T.
```
Write $`G=q_y(X)-q_x(X)`$ and $`L=\|G\|`$. By (1),
```math
     G=F+a(v-u)+(b-a)v,\qquad
     |a|+|b|=|b-a|\le L+9d.
```
In particular $L\ge10^6 d$. The key point is that we recover **(1) with $L$ in place of $d_X$** for the pair $xy$ at $X$.

Indeed, letting $P$ denote orthogonal projection perpendicular to $u$,
```math
     T\|P G\|\le T\|P F\|+T |b|\,\|v-u\|
            \le d^2+8|b|d\le L^2.
```
Exchange $x,y$ for the other transverse bound. The direction bound follows from $d\le L$ and the shortness from $L\le d_X$. This proves the claim regardless of how small $L/d_X$ is. [Residual.lean](Voronoi/ChordSpeed/Residual.lean) · [Width.lean](Voronoi/ChordSpeed/Width.lean) · [Thin.lean](Voronoi/ChordSpeed/Thin.lean)

## 3. Testing a point beyond the old contact

Use $X$ as the reference observation. Set
```math
                              h_{xy}=L/r_X .
```
At any later mark $Y$ winning on $x$, let $m=m_x(X)$, $n=m_x(Y)$, and $`a=\|q_x(Y)-q_x(X)\|`$.

**Speed lemma.** Even if $y$ no longer wins at $Y$,
```math
                         r_Y h_{xy}\le 16a.                        \qquad (3)
```
If $Y$ is a later observation on $xy$ itself, then
```math
           a\le8r_Y h_{xy},\qquad
              \|q_y(Y)-q_x(Y)\|\le4r_Y h_{xy}.                     \qquad (4)
```

**Proof.** Tangency gives
```math
             2r_X m\cdot G=L^2,\qquad
             r_X m\cdot v=v\cdot G .
```
The rightmost scalar product has absolute value between $L/2$ and $L$, by the transverse bound just proved. Since $m-n$ is perpendicular to $u$, (2) gives
```math
      r_X|(m-n)\cdot G|\le L^2/1000,\qquad
      r_X|(m-n)\cdot v|\le8L/1000 .
```
In particular
```math
                  n\cdot G\ge0,\qquad
                  h_{xy}/3\le |n\cdot v|\le2h_{xy}.                \qquad (5)
```
[Chord.lean](Voronoi/ChordSpeed/Chord.lean) · [Stability.lean](Voronoi/TravelSpeed/Stability.lean) · [Normal.lean](Voronoi/TravelSpeed/Normal.lean)

The old contact on $y$ alone may test a very small scalar product $n\cdot G$. Move it by $a$ along $y$ in the direction making the product larger. This makes our test sensitive to $|n\cdot v|$, which is of order $h_{xy}$. Specifically, choose $`\epsilon\in\{-1,1\}`$ with $\epsilon n\cdot v=|n\cdot v|$ and put
```math
                 H=q_y(X)+\epsilon a v-q_x(Y).
```
We have $a\ge10^6d_X\ge L$. Hence $`\|H\|\le3a`$. The displacement on $x$ is perpendicular to $n$, so $n\cdot H=n\cdot G+a|n\cdot v|$. The open ball at $Y$ misses **every** point of $y$. Thus
```math
              2r_Y a |n\cdot v|\le 2r_Y n\cdot H
                     \le\|H\|^2\le9a^2 .
```
This proves (3). [Probe.lean](Voronoi/TravelSpeed/Probe.lean) · [Lower.lean](Voronoi/TravelSpeed/Lower.lean)

When $y$ still wins at the later observation, apply Section 2 to $X,Y$. The new chord has length at most twice the absolute value of its component along $v$, which by tangency is $r_Y|n\cdot v|$. This proves the length bound in (4). The traveled distance is at most the new length plus $9d_X$, and the new length is at least $10^6d_X$. This proves (4). [Upper.lean](Voronoi/TravelSpeed/Upper.lean)

## 4. A meeting of two edges

Number the retained observations starting at zero. Each edge $e$ takes observation 1 for its reference $X_e$. Fix one of its two contacts there as $P_e$. The choice at one edge need not agree with the choice at a neighbor. Let $A$ be the maximum empty radius in observation 3 among the edges, assuming the graph is nonempty.

**Claim.** For any two edges $e,f$ meeting at a label $x$,
```math
                  h_e\le128h_f,\qquad
                  \|P_e-P_f\|\le200 A h_f.                           \qquad (6)
```

Take $Y$ to be observation 3 on $f$. Write $L'$ for the chord length there. The coordinate along $U$ of $`q_x(X_e)`$ lies between the coordinates of the two contacts at $Y$. To see this, orient the coordinate so $x$ moves to the right. At observation 0 on $f$ the two coordinates differ by at most the diameter at that mark. Travel on $x$ to $X_e$ exceeds this diameter. Travel on the other line of $f$ to $Y$ is to the left. Finally $x$ advances from $X_e$ to $Y$. This proves the bracketing assertion. The [formal argument](Voronoi/Opposed/Bracket.lean) uses the stronger comparison in [Switch.lean](Voronoi/Travel/Switch.lean), also using observation 2.

Since $|u_x\cdot U|\ge 1/2$, the travel along $x$ from $X_e$ to $Y$ is at most $2L'$. Now (3) and (4) give
```math
             r_Y h_e\le 16\cdot 2L'\le 128 r_Y h_f.
```
This proves the first assertion. To bound the distance between origins, go by the two reference contacts on $x$ and the later contact at $Y$. The two moves along $x$ have lengths at most $2L'$ and $`8r_Yh_f`$. The two reference chords have lengths at most $A h_e$ and $A h_f$. The sum is below $200 A h_f$. [Neighbors.lean](Voronoi/TravelSpeed/Neighbors.lean) · [Base.lean](Voronoi/Opposed/Base.lean) · [Prices.lean](Voronoi/Opposed/Prices.lean)

## 5. Choosing the origins

Put $`w_e=A h_e`$. We can now group edges by position **and** scale, with no loss for the spread of the scales. In the product of Euclidean three-space and the real line use the maximum of the two distances. Give each edge the point
```math
                                (P_e,w_e).
```
Choose a remaining edge $k$ of smallest width $w_k$ as representative and take into its group all remaining points at distance at most $w_k/1000$. Repeat to exhaustion. In a group,
```math
                  h_k\le h_e\le 2h_k,\qquad
                  \|P_e-P_k\|\le w_e.
```
At each vertex, (6) makes all incident widths comparable within a constant factor. The corresponding representatives are in a ball of radius a constant times the smallest incident width. Two representatives are separated by at least the smaller of their widths divided by 1000. Thus there are only constantly many groups at this vertex, by packing in four dimensions. [GroupNet.lean](Voronoi/Exponent/GroupNet.lean) · [Packing.lean](Voronoi/TravelNet/Packing.lean) · [Collect.lean](Voronoi/TravelNet/Collect.lean)

For the group of $k$ take $P_k$ as origin. Use all observations after observation 3. If $Y$ is such an observation of $e$ then $r_Y\ge 10^{16}A$. A reference contact of $e$ is within $2 A h_e$ of the origin, allowing for the possible use of the other endpoint. By (3) and (4) each later contact $Q$ satisfies
```math
                r_Y h_k/32\le\|Q-P_k\|\le20r_Y h_k .
```
The minimum and maximum empty radii of the observation therefore give a common closed interval of distances for the group. Successive intervals are separated by a factor greater than 100. [Origins.lean](Voronoi/Opposed/Origins.lean) · [Ring.lean](Voronoi/TravelBands/Ring.lean)

Apply the [moving-pairs theorem](MOVINGPAIRS.md#5-arbitrary-input-in-the-diagram-proof) to each group. It supplies the weighted estimate, and each vertex pays only constantly many times. This finishes the opposite direction case. [Test.lean](Voronoi/TravelBands/Test.lean) · [Both directions](Voronoi/TravelBands/Bound.lean)

Taking $b$ just large enough for both tests costs only polynomially many observations. The initial word selection and summation over the roles therefore preserve a single exponential of a polynomial in $s+2$. [Selection by signs](Voronoi/TravelTest/Sparse.lean) · [Rates.lean](Voronoi/TravelTest/Rates.lean)

## 6. Application to the normal test

In [the normal order for travel](TRAVEL.md#4-finding-the-two-orders), the test concerns pairs visible in a sequence of separated annuli about one augmented normal. Here the planes or origins of the preceding arguments are auxiliary. We need the bound for this original sequence of annuli.

* On the near observations, the radius of the empty ball runs in reverse order to the annuli. The [comparison of two annuli](Voronoi/Travel/Views.lean) gives $`10^{16}r_X\le r_Y`$ even for two marks with no common label. At a shared label it also bounds the change of contact and normal. Thus reversing the rows gives exactly [the hypotheses of Section 1](Voronoi/LocalRoad/Close.lean).
* The far observations use the [angular test](ANGULAR.md) with one common direction and common ranges, so its length $a$ is fixed. For $b$ rows required in Section 1 take $2(a+b)+1$ annuli. Use the first annulus to control the width of the reference normal. For each pair, the remaining annuli give enough observations of one kind in a subset of rows. The [sum over the choices](Voronoi/LocalRoad/Tally.lean) costs at most $2^{2(a+b)+1}$.

This gives a [test on the augmented normals](Voronoi/LocalRoad/Draw.lean) with polynomial length in $s+2$ and single exponential price. Equality of the keys implies the same dyadic radius band, after splitting into boundedly many classes.

The first order groups the marks by the position of one contact at scale $D$. Recenter each group by [translation](Voronoi/LocalRoad/Shift.lean), which preserves (1). The test on the group representatives uses moving pairs again. [Combining the two keys](OVERLAY.md) **adds** the lengths and takes the larger price, apart from a bounded factor. Thus on the marks of the travel argument we obtain a [single spatial test](Voronoi/LocalRoad/Groups.lean) with polynomial length and single exponential price. Counting the repetitions needed to pass from such a test to all marks is a separate step.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
