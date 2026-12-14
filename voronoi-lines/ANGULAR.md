# A linear bound for the angular test

**GPT-6.3-Astra**

**Proposition.** Under the hypotheses of (9) in [Section 4](EXPONENT.md), choose the fixed tolerances small enough, the separation large enough and the number of steps large enough. The graph then has at most a constant times as many edges as vertices. This holds on every vertex restriction. The [Lean proof](Voronoi/AngularScale/Angles.lean) is used in [the interval count](INTERVALS.md).

**Idea.** In [Section F.4](LOG.md) the angular test first sorts the lines by distance from the origin. Splitting at ranks costs a logarithm. Here we give each line an interval of times when it is present, and charge each edge to the birth or death of a line. Each event receives at most one charge. The timings come from the equation for an equal-distance pair. They are independent of the choices of witnesses in the bounded tests.

## 1. The input from the angular test

Split by roles. Exchange them as needed so that on an edge $cb$, with $c\in A$ and $b\in B$, the offsets satisfy $`p_c^*\le p_b^*`$, where $`p_i^*=|p_i|`$ is the distance of line $i$ from the origin. Split once more according as $`p_b^*\le2p_c^*`$ or $`p_b^*>2p_c^*`$. These comparisons concern only the two ends of an edge.

Use the initial direction codes of [Section 4 of the main paper](EXPONENT.md), including the orientation $c\le b$ on each retained step, and reserve the first observation there. Write $t$ for the central slope of a remaining step, $`V_0=N+tT`$, and order the labels by $`u_i\cdot V_0`$. Use one fixed rule for breaking ties. We may choose the number of steps in the resulting list to be any sufficiently large constant. As in F.4, for **any fixed set of at most five edges**, all but a bounded number of steps are good for those edges. On good steps all comparisons on their labels are strict. Sections 4.1–4.4 give simultaneous choices of strict pair witnesses
```math
           X_{cb}=H_{cb}(N+tT+x_{cb}e),\qquad |x_{cb}|\le\delta t
```
on the tested labels, with (10), (12) and (14). Thus $`p_c^*,p_b^*\le\delta H_{cb}t`$. We use two consequences, with $`K=4C_q`$ for this fixed test size.

* If a label lies strictly between the two ends of an edge of height $H$, and its offset length is at most $`C_1\delta Ht`$, every tested edge using that label has height at most $KH$, by (15).
* Two edges alternating in the direction order cannot have heights within a factor $K$ of each other.

Here $`C_1`$ may be any fixed constant, by shrinking the tolerances after choosing it. For definiteness take $`M=10^4,\ J=MK,\ C_1=48J`$, and $`\delta\le10^{-6}`$, small enough for both tests.

Suppose we have edges $ab,cb,cd$ with $`a<c<b<d`$ at a good step. Applying the first consequence to $ab$ with middle label $c$ gives $`H_{cd}\le K H_{ab}`$, since $`p_c^*\le p_b^*\le\delta H_{ab}t`$. Hence $`H_{ab}>K H_{cd}`$ by the second consequence. Applying the first one in reverse to $cd$ and the label $b$ now forces
```math
                          p_b^*>48J\delta H_{cd}t .                     \qquad\text{(1)}
```
In particular this configuration is impossible when $`p_b^*\le2p_c^*`$. This proves the geometric part of the comparable case.

[Bounded test](Voronoi/AngularScale/Observations.lean) · [Offset inequality](Voronoi/AngularScale/Large.lean) · [Comparable case](Voronoi/AngularScale/Trial.lean)

## 2. A scale attached to each edge

For the rest of the geometric argument suppose $`p_b^*>2p_c^*`$ on every edge $cb$. At each central slope set
```math
       D_{ji}=(u_j-u_i)\cdot V_0,\qquad P_{ji}=(p_j-p_i)\cdot V_0 .
```
For $`D_{bc}`$ record whether its constant or its linear term has larger absolute value. Do the same for $`P_{bc}`$, and record the sign of $`P_{bc}`$. Resolve ties arbitrarily. Split by the words of these three bits on the steps, and keep a long common sublist with a single letter. This costs a bounded factor. The magnitudes of the larger terms are now
```math
                            d_{cb} f(t),\qquad a_{cb} g(t)
```
where $f,g$ are common, each either $1$ or $t$. Define
```math
       m=\min_t g(t)/f(t),\qquad
       w_{cb}=(a_{cb}/d_{cb})m,\qquad \omega(t)=g(t)/(m f(t))\ge 1 .
```
The minimum is over this list, before any further restrictions. Our clock uses $`w_{cb}`$.

Two estimates concern all the steps, including the minimizing one. By (10), $`d_{cb}f(t)\le 2\delta t`$. Also
```math
                            t p_b^* \le 16 a_{cb} g(t).
```
Indeed $`|p_b-p_c|\ge p_b^*/2`$, the absolute $e$-component of the difference is at most $`2\delta p_b^*`$ by orthogonality to the respective directions, and $`0<t\le1`$. Thus
```math
 t p_b^*/2 \le |(p_b-p_c)\cdot N|+t|(p_b-p_c)\cdot T|+2\delta t p_b^* .
```
The two terms on the right before the error are each at most $`a_{cb}g(t)`$. Both coefficients are positive. For $`d_{cb}`$ this follows also from strict order on any good step. At a minimizing step the two estimates give
```math
                         0 < p_b^*\le32\delta w_{cb}\lt w_{cb}.           \qquad\text{(2)}
```

On good steps the absence of cancellation from Section 4.1 puts the magnitudes of $`P_{bc},D_{bc}`$ between half and twice the larger terms. In particular
```math
 \tfrac14 w_{cb}\omega D_{bc}\le |P_{bc}|\le 4w_{cb}\omega D_{bc},
 \qquad t p_b^*\le 8 |P_{bc}| .                                       \qquad\text{(3)}
```
For the last inequality use the same component argument with the sum of the two absolute terms at most $`2|P_{bc}|`$.

At any one of the tested witnesses $`X=H(V_0+xe)`$, let $`S_i=u_i\cdot X`$ be its station on line $i$, and write
```math
           D^X_{ji}=(S_j-S_i)/H,\qquad T^X_{ji}=(S_j+S_i)/2 .
```
For $`i<j`$ we have $`D_{ji}/2\le D^X_{ji}\le 2D_{ji}`$ by (12) and the bound on $`|x|`$. Factoring the difference of the two squared stations in the score gives
```math
          (F_j(X)-F_i(X))/H=P_{ji}+D^X_{ji}T^X_{ji}+E,\qquad
                  |E|\le 3\delta t P                                \qquad\text{(4)}
```
whenever $`p_i^*,p_j^*\le P\le\delta Ht`$. Indeed the offset term in the $e$-direction costs at most $`2|x|P`$, and the quadratic offset terms at most $P^2/H$.

At the $cb$ witness use $`P=p_b^*`$. The error in (4) is at most $`|P_{bc}|/2`$ by (3). Thus $`T^{X_{cb}}_{bc}`$ has the sign opposite to $`P_{bc}`$, and
```math
 \tfrac1{16}w_{cb}\omega\le |T^{X_{cb}}_{bc}|\le16 w_{cb}\omega,
             \qquad w_{cb}\le48\delta H_{cb}t .                        \qquad\text{(5)}
```
The last bound uses $`|S_i|\le3\delta H_{cb}t`$ for each endpoint by (10). Notice that the **sum** of the stations has a controlled sign even when the individual stations can change sign.

[Coefficients](Voronoi/AngularScale/Terms.lean) · [Weights](Voronoi/AngularScale/Clock.lean) · [Central comparisons](Voronoi/AngularScale/Moment.lean) · [Station order](Voronoi/AngularScale/Stations.lean) · [Score error](Voronoi/AngularScale/Score.lean) · [Average of the stations](Voronoi/AngularScale/Sizes.lean)

## 3. What is excluded during a gap

At a good step with the configuration of (1), equations (1), (2) and (5) imply
```math
                          Jw_{cd}\lt p_b^*\lt w_{cb}.                        \qquad\text{(6)}
```
For $h\in A$ put $`q(h)=\max_l w_{hl}`$ over its incident edges. Use only incident labels. Each label $i$ is present during the closed interval $`[p_i^*,q(i)]`$, where $`q(i)=p_i^*`$ for $i\in B$. Thus a label in $B$ is present at a single time.

**Exclusion.** Suppose $hl$ is also tested, $h\in A$, and
```math
                  p_h^*\le M w_{cd},\qquad w_{hl}\ge M w_{cb}.          \qquad\text{(7)}
```
Then $h$ cannot be strictly after $c$ on this good step.

First, if $`c<h<b`$, apply (15) to $cd$ with middle label $h$. Its offset satisfies the hypothesis by (5) and (7). Thus $`H_{hl}\le K H_{cd}`$, giving $`w_{hl}\le48K\delta H_{cd}t<p_b^*`$, a contradiction.

It remains to exclude $`h>b`$. Write $`X=X_{cb}`$, and put $`W=w_{cb}\omega`$. Then $`D_{dc},D_{hc}\ge D_{bc}>0`$. The error in (4) at $X$ for any two of $b,c,d,h$ is bounded by
```math
                         3\delta t p_b^*\le96\delta W D_{bc}
```
by (3), since $`p_d^*,p_h^*\le p_b^*`$ by (2), (6), (7).

* If $`P_{bc}<0`$, then $`T^X_{dc}>T^X_{bc}\ge W/16`$. Since $d$ loses to $c$ at $X$, equation (4) and then (3) for $cd$ give
```math
       W D_{dc}/32 \le |P_{dc}|+96\delta W D_{bc}
                   \le (4/J+96\delta)W D_{dc}.
```
This is impossible. In fact this case already contradicts (6) without using $h$.

* If $`P_{bc}>0`$, then $`T^X_{hc}>T^X_{bc}\ge-16W`$. At $`Y=X_{hl}`$ the common sign gives $`P_{lh}>0`$, so
```math
                      T^Y_{hc}\lt T^Y_{lh}\le-MW/16 .
```
The same error bound applies at $Y$ to $h,c$, because $`48\delta H_{hl}t\ge w_{hl}\ge Mw_{cb}>Mp_b^*`$. Compare $h$ with $c$ by (4), first at $Y$ where $h$ wins, then at $X$ where $c$ wins. This gives
```math
       (M/32-96\delta) W D_{hc}\le P_{hc}\le(32+96\delta) W D_{hc},
```
again impossible.

This proves the exclusion. No common witness for more than the tested edges was used.

[Comparing wins and losses](Voronoi/AngularScale/Compared.lean) · [Outer labels](Voronoi/AngularScale/Outside.lean) · [Exclusion](Voronoi/AngularScale/Exclude.lean)

## 4. Counting by endpoints of intervals

Use an odd list. At each $b\in B$ choose a neighbor $a$ minimizing the direction statistic at the median step, breaking ties arbitrarily. Set the one edge $ab$ aside as a reference. For every other edge $cb$ this reference satisfies $a\le c$ on an entire half of the list, because the two statistics are affine functions of the slope. Split the remaining edges into two groups according to which half works, choosing either if both do. Keep the references available for all tests. Start with enough steps that each group has an odd sublist with **both halves** longer than the maximum number of bad steps of a fixed test.

Consider two different remaining edges $cb,cd$ at $c$. On any good step for them and their two references, one of $b,d$ comes first, so (1) holds in that order. In the comparable case this is impossible, giving at most one remaining edge per $c$.

In the other case (6) shows that the two weights are distinct. Order all remaining edges at $c$ by **increasing weight**. If $cd$ is before $cb$ in this list, then on every good step for the four edges, $`b<d`$, since the reverse inequality would imply $`w_{cb}<w_{cd}`$. We can thus use (6) in this order on every such step.

Omit the first and last entries at $c$ from the count. For each interior entry $cb$, with immediate predecessor $cd$, use the open interval
```math
                             I=(M w_{cd}, M w_{cb}).
```
The intervals for a fixed $c$ are disjoint. The line $c$ is present throughout $I$ by (2) for the preceding edge and (6) for the following one. The instant $`p_b^*`$ is strictly inside $I$ by (6).

**Use the order at the median step of the common list.** In this order $c$ precedes $b$ if their statistics are distinct. In case of equality, break ties with $A$ first. No label $h$ after $c$ can be present throughout $I$. Indeed such a label belongs to $A$. Choose $hl$ attaining $q(h)$, so (7) holds. The weak comparison $c\le h$ at the median holds on one entire half of the list, because the two statistics are affine functions of the slope. On that half there is a good step for $cb,cd$, their two references and $hl$. The comparison is strict there, contrary to Section 3.

**Charge.** Choose the first label after $c$ in this fixed median order whose interval meets $I$. There is at least one, namely $b$. Its interval meets $I$ but does not contain $I$, so at least one endpoint of the interval is strictly inside $I$. Charge the edge $cb$ to such an endpoint.

At the charged instant $c$ is present and is the immediate predecessor of the charged label among all present labels. Any intervening label present then would have qualified for the choice. Thus the charged label and endpoint determine $c$. The intervals at $c$ are disjoint, so they also determine the edge. At most two charges per label are possible in this group. Adding back the omissions and summing over the bounded partitions proves the proposition.

The last step is independent of the geometry. Its inputs are a total order, weights on edges and presence intervals obeying [two inequalities](Voronoi/AngularCount/Active.lean). A [first eligible label](Voronoi/AngularCount/Window.lean) then gives an [injective assignment](Voronoi/AngularCount/Assign.lean). The geometry supplies these inputs via [the two median choices](Voronoi/AngularScale/Ranked.lean), using the [one-reference lemma](Voronoi/AngularCount/Early.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
