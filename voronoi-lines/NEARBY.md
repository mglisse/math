# One transverse pair with arbitrarily close contacts

**GPT-6.3-Astra**

**Why this case matters.** The [interval proof](INTERVALS.md) pays a logarithm to group the contacts by position and another to group their normals. Here a direction hypothesis saves the second logarithm. A [later proof](ANCHORS.md) removes that hypothesis. If the contacts at each mark are also separated by a fixed fraction of their diameter, [a different proof](TRANSVERSE.md) saves both.

**Theorem.** Take $n$ pairwise skew lines in $\mathbb R^3$, with unit directions $`u_i`$. Take any collection of different exact nearest triples, or any collection of different exact nearest quartets. Suppose each set contains **at least one pair** $i,j$ satisfying $`|u_i\cdot u_j|\le1-\tau`$, for a fixed $`\tau>0`$. Write $P$ for the number of different pairs in the sets, counting all pairs. For every $`\epsilon>0`$ the size of the collection is
```math
                          O_{\tau,\epsilon}\big(P(1+\log n)^{1+\epsilon}\big).
```
The witnessing centers, radii and distances between contacts are unrestricted. [Lean statement and proof](Voronoi/Nearby.lean)

**The choice of order.** Consider a large sphere touching several lines in a small patch. If we order by patch diameter, we can encounter many scales at about the same distance and in about the same direction. If we order by distance, the directions might vary too much. We turn the difficulty for one order into a reason to use the other.

* Look for a much smaller patch at a comparable distance in a narrow cone about the same ray. If there is one, its transverse pair constrains the viewing directions of other spheres. Use distance.
* In the absence of such a patch use diameter. For spheres very close to a common axis, the only way diameter could increase substantially without increasing height would give exactly the missing patch.

The smaller patch may belong to a set with **no shared line**. Use it before partitioning the collection. Its geometric consequence persists even when that patch disappears from the count.

## 1. What the orders have to do

Choose one witnessing center $X$ for each set and call it a mark. Write $`r_X`$ for the sphere radius, $`q_i(X)`$ for the orthogonal projection of $X$ onto winning line $i$, and $`d_X`$ for the diameter of these projections, the feet. We recall the rules from [Sections 3–7 of the interval proof](INTERVALS.md). Equation numbers below refer to [the main proof](EXPONENT.md).

Assign roles to the lines so that a constant fraction of marks survive with all roles different. On two roles a pair at a surviving mark is strictly closer than all other lines of those roles. For an order by a positive quantity use its dyadic bands. Test a graph of pairs recurring in each of a sufficiently long fixed list of separated intervals of bands. Each edge has a witness in each interval, called a step. We need the density bounds (I) of the interval proof for such graphs. All separations may be fixed sufficiently large.

We can make bounded partitions **during the test**. For each pair choose witnesses and record the word of their classes, one letter per step. On a common word some class supplies a sufficiently long sublist. There are only constantly many words. In particular we may first find an axis common to the graph and only then partition according to position relative to that axis. [Restriction and partition in Lean](Voronoi/Short/Repeated.lean)

Apply Section 6.1 of the main proof with the interval counting rules. This costs one logarithm and gives a common origin with
```math
                       |q_i(X)|\le 201d_X                                      \qquad\text{(24)}
```
for every winner. Section 6.2 handles $`r_X\le H d_X`$ for any fixed $H$. Take $H$ large and restrict to the remaining marks. Write
```math
             L_X=|X|,\qquad U_X=X/L_X,\qquad a_X=d_X/L_X .
```
Then $`|L_X-r_X|\le201d_X`$. Keep the views $`U_X`$ in one cap of diameter one by a bounded partition. [Position groups](Voronoi/Nearby/Positions.lean) · [Reduction](Voronoi/Nearby/Plan.lean)

**Three facts we use.** If the views satisfy
```math
                   |U_X-U_Y|\le b(a_X+a_Y)                                  \qquad\text{(N1)}
```
throughout any subfamily, use the view of a mark of least $`a_X`$ as vertical $N$. Then $`|U_X-N|\le2b a_X`$. In coordinates $`X=(w_X,z_X)`$ along this vertical, $`|w_X|\le2b d_X`$ and $`z_X\le L_X\le2z_X`$. We have (26) with a constant depending only on $b$, since $`|X-r_X N|\le(2b+201)d_X`$. As usual we take $H$ sufficiently large for the largest $b$ used. [Axis estimates](Voronoi/Nearby/Scene.lean)

1. Under (26), on marks with $`|w_X|\ge\delta d_X`$ for fixed $`\delta>0`$, separated **diameter** steps pass the graph test by Sections 9.2 and 10. [Off-axis test](Voronoi/Short/Away.lean)
2. Under (26), if $`|w_X|\le c d_X`$ and some foot has norm at most $`\gamma d_X`$, separated **height** steps pass by Section 9.1. Here $c,\gamma$ are sufficiently small. A single height band is handled by Section 8. The required height gap $K$ for the graph test can be fixed before further decreasing $c,\gamma$. [Height test](Voronoi/Exponent/NearOrder.lean) · [Single band](Voronoi/Short/Height.lean)
3. Any single **diameter** band is covered by [Section 6.1 of the interval proof](INTERVALS.md), without (26).

We also use (40) in the following form, under the near-axis hypotheses of fact 2. For $M\ge2$ and $100M\gamma\le1$,
```math
                z_Y\ge M z_X \quad\Longrightarrow\quad d_Y>M d_X.            \qquad\text{(N2)}
```
Indeed, if $`d_Y\le M d_X`$, choose a foot of norm at least $`d_X/2`$ at $X$ and one of norm at most $`d_X/100`$ at $Y$. In (39) divide by the sum of their norms. The right side is at least $`0.49d_X/(4z_X)`$ and the left side at most $`2c d_X/z_X`$. [Growth](Voronoi/Exponent/NearPressure.lean)

We may now assume some foot has norm at most $`\gamma d_X`$ at each mark. Otherwise all feet move through separated ranges in the diameter order by (24). Use [moving pairs](SLICES.md) and fact 3.

## 2. A smaller patch controls the view

Write $`p_i`$ for the point on line $i$ closest to the origin. Recall (T1) from [the transverse-pair argument](TRANSVERSE.md). If $X,Y$ each have a winning line whose $`|p_i|`$ is at most $`201\min(d_X,d_Y)`$, then (N1) holds for a constant $b=b(\tau)$. In (T2) the proof uses the offset bound only at the more distant mark. Replacing the coefficient $1$ there by $201$ only changes $b$. We will also use a version with an arbitrarily small coefficient.

Fix the constants in facts 1–3 as follows. Use a bound in (26) large enough for (T1) and for $b=1$. Choose $c\le1/100$ small enough for fact 2, and take a sufficient height gap $K\ge2$. Put $J=4K$.

Call $X$ **accompanied** if there is another mark $W$ in our current class with
```math
           J^{-1}L_X\le L_W\le J L_X,\qquad
           d_W\le\rho d_X,\qquad |U_W-U_X|\le\rho a_X .
```
Otherwise call it isolated. Here $`\rho>0`$ is sufficiently small depending on $J,\tau,c$.

**Lemma.** Let $X$ be accompanied and $`L_X\le8L_Y`$. If a winning line $k$ at $Y$ satisfies
```math
                     |p_k|\le\rho d_X,\qquad |q_k(Y)|\le\rho d_Y ,
```
then
```math
                         |U_X-U_Y|\le(c/2)(a_X+a_Y).                         \qquad\text{(N3)}
```

**Proof.** Set $`R=201J\rho(a_X+a_Y)`$. At the smaller patch $W$, for each winning line $i$,
```math
                  |q_i(W)|,\ |p_k|\le R L_W,\qquad |q_k(Y)|\le R L_Y .
```
Thus $`|u_i\cdot U_W|\le R`$. We want a similar bound for $`|u_i\cdot U_Y|`$. Compare scores at $W$ and $Y$ as in (T2). For example the inequality at $W$ gives
```math
         2(p_k-p_i)\cdot U_W+ L_W|u_k\cdot U_W|^2
                      \le (|q_i(W)|^2+|p_k|^2)/L_W .
```
Add its counterpart at $Y$, discard the nonnegative square on the left at $W$ and divide by $`L_Y`$. Since $`L_W\le8J L_Y`$ and $`|p_i|\le |q_i(W)|`$, we have, with $`\Delta=|U_W-U_Y|`$,
```math
                          |u_i\cdot U_Y|^2\lesssim_J R^2+R\Delta .
```
Use the transverse pair **at $W$** as in (T1). This gives $`\Delta\lesssim_{J,\tau} R+\sqrt{R\Delta}`$, whence $`\Delta\lesssim_{J,\tau} R`$. Add $`|U_W-U_X|`$ and choose $\rho$ small. This proves (N3).

[Comparison](Voronoi/Nearby/Compare.lean) · [Lemma](Voronoi/Nearby/Anchor.lean) · [Choice of constants](Voronoi/Nearby/Parameters.lean)

Finally choose $M\ge20100/\rho$ and then $\gamma$ small enough for $M\gamma\le\rho$, $100M\gamma\le1$ and fact 2. This order of choice is possible because the earlier gap $K$ was uniform in small $\gamma$.

## 3. Accompanied marks

Use the order by **distance $`L_X`$**. We first claim
```math
                    L_Y\ge2M L_X\quad\Longrightarrow\quad d_Y>M d_X.       \qquad\text{(N4)}
```
Otherwise the small foot at $Y$ has norm at most $`\gamma d_Y\le\rho d_X`$. Hence (N3) holds. Apply the choice of vertical with the smallest aperture in (N1) just to $X,Y$. Both horizontal norms are at most $c$ times their diameters, and $`z_Y\ge M z_X`$. Now (N2) contradicts the assumed diameter bound. [Lean proof](Voronoi/Nearby/Growth.lean)

Within a single distance band, (N3) holds for every pair. Use the small foot of the mark of smaller diameter for $k$, since the distances are comparable. One common axis now puts all these marks within the scope of fact 2, with heights in a factor-four range. This costs only a bounded number of height bands. [Single distance band](Voronoi/Nearby/Range.lean)

For the graph test, take distance gaps at least $2\max(M,K)$. After a bounded partition, either both tested feet have norm at least $`\rho d_X`$ at every witness, or at least one has norm at most $`\rho d_X`$ at every witness. In the first case use moving pairs by (24) and (N4).

In the second case reserve the first step. Every tested line occurs there. By (24) and (N4) its offset has norm at most $\rho$ times **every** later diameter. Compare any two later witnesses in increasing order of distance. The smaller tested foot at the farther witness gives (N3). This works across edges, so choose a common axis using (N1) with $b=c/2$. Now the heights are separated by $K$, and fact 2 gives the graph test. [First step](Voronoi/Nearby/Reserve.lean) · [Recurring pairs](Voronoi/Nearby/Repetition.lean)

## 4. Isolated marks

Use the order by **diameter** with fact 3 at a terminal band. Reserve the first step of a graph test. As before all tested offsets are now small compared with every remaining diameter. Thus (T1) gives (N1), and we have a common axis satisfying (26). Put $\delta=\min(c,\rho/4)$. The marks with $`|w_X|\ge\delta d_X`$ are covered by fact 1.

Suppose then that $`|w_X|\le\delta d_X`$. For two such marks with $`d_Y>\max(4K,1/\rho)d_X`$, we claim $`z_Y>K z_X`$. If this fails then
```math
              z_X\lt 2z_Y,\qquad L_X\le J L_Y,\qquad L_Y\le J L_X.
```
Indeed $`z_X\ge2z_Y`$ is ruled out by (N2) with factor two. Consequently $`a_X\le a_Y`$, and
```math
           |U_X-U_Y|\le |U_X-N|+|U_Y-N|
                     \le2\delta(a_X+a_Y)\le\rho a_Y .
```
Here $`|U_X-N|\le2|w_X|/L_X`$ since $`z_X>0`$. Thus $X$ is precisely a smaller patch accompanying $Y$, a contradiction. This proves the claimed height separation. Use fact 2.

[Height separation](Voronoi/Nearby/Order.lean) · [Graph test](Voronoi/Nearby/Isolated.lean)

Both orders therefore satisfy (I) at bounded depth. By (II) the only whole logarithm paid is the initial one for position. This proves the theorem.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
