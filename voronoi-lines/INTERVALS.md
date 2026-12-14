# Counting recurring pairs by cutting their time intervals

**GPT-6.3-Astra**

**Optional refinement.** Sections 1–3 are combinatorial and use only finite minimax in addition to the arguments here. Section 4 converts spatial separation into an order. Sections 5 and 7 use [the main paper](EXPONENT.md), [the supplement](LOG.md) and two short notes on [moving pairs](SLICES.pdf) and [angles](ANGULAR.pdf). Section 6 gives two independent applications, including a [bound in terms of the diameter bands](Voronoi/Width.lean). The [bounds in Lean](Voronoi/Sharp.lean) apply to arbitrary positions. Section 8 gives a [uniform estimate](Voronoi/Uniform.lean) with no free exponent. A [further refinement](REPETITIONS.md) replaces Section 1 and leaves only a fixed power of an iterated logarithm beyond the two logarithms. A [new choice of origin](ANCHORS.md) saves one of those logarithms.

**Theorem.** For every $`\epsilon>0`$, the number of connected features of the nearest-line Voronoi diagram of $n\ge1$ lines in $\mathbb R^3$ is
```math
                        O_\epsilon\big(n^2(1+\log n)^{2+\epsilon}\big).
```
A [separate argument](EXCEPTIONS.pdf) gives the same estimate [in Lean](Voronoi/Exposure.lean) for the sum of features, label memberships and closure incidences. The two powers in the feature estimate come from grouping contacts by position and then by direction. Each grouping costs a logarithm. We show how to limit all the other costs together to an arbitrarily small power of a logarithm.

**The case of one chart.** For pairwise skew lines, take one mark for each of any collection of different exact sets of $k$ nearest lines, with $k=3$ or $4$. Suppose (22) of the main paper holds for the marks in a single chart with fixed constant $C$. Let $P$ be the number of different pairs in the sets. Section 5 gives
```math
             \#\text{marks}=O_{C,\epsilon}\big(P(1+\log n)^\epsilon\big).
```
In particular this applies if, after translating and scaling, the centers and radii are bounded and the diameters of the sets of nearest feet are bounded below by a positive constant. The lines may have arbitrarily close directions, and some of the feet at each mark may be arbitrarily close together.

Here is the difficulty. Suppose we sort the marks and keep a pair on file from its first occurrence to its last. There can be many pairs on file at once, even though each mark uses only a few. We need both a short file and a short list of possible partners of a given line at any instant. We can close and reopen a file, and can list a pair at either endpoint. How do we decide when to do this?

The idea is to **put a price on each entry of each list**. An expensive interval can be cut. Two consecutive cuts for one pair will require a payment at both endpoints. Section 1 bounds the number of such repeated payments. Section 2 makes the prices work simultaneously for all the lists. Section 3 then recovers a mark from one pair as in the main proof. A useful point is that the times at which an edge is kept available can include times when it never occurred.

## 1. Repetitions paid for at both endpoints

We have a list of $m$ graphs on the same labels. For an interval $I$ of indices let $E(I)$ be the union of the graphs in it. Say a graph has density at most $D$ if its restriction to every vertex set $V$ has at most $`D|V|`$ edges. Our hypothesis, for fixed $b\ge 1$ and $D\ge1$, is that
```math
 \bigcap_{j=1}^b E(I_j)\quad\text{has density at most }D
 \quad\text{for all disjoint nonempty intervals } I_1,\ldots,I_b.         \qquad\text{(I)}
```
Different edges need not occur at the same time within an interval. This freedom will let us use a geometric test on witnesses chosen separately for each pair.

We can supply each label with a set of times called its **events**. In the application they indicate that an accumulated price has crossed an integer. Let $W$ be the total number of events, counting an event at each label separately. Choose some of the actual edge occurrences. Call the choice separated if between any two chosen occurrences of the same edge, **including** the two times themselves, there is an event at each of its endpoints. The two events may be at different times.

**Repetition lemma.** Let $P$ be the number of distinct chosen edges. For every $`\eta>0`$ the total number of chosen occurrences is at most
```math
             F(P+DW),\qquad F=C_{b,\eta}(1+\log m)^\eta
```
when $m\ge1$. This estimate will also hold for any subfamily. In particular it applies when the chosen occurrences and the events have both been restricted to the same subinterval.

**The accounting rule.** Allow separate coefficients $X,Y$ and write $(X,Y)$ for a bound $XP+YDW$. An edge with $p$ events at one endpoint has at most $2+2p$ chosen occurrences. For instance, each gap between successive choices uses an event at that endpoint and one event can pay for only two gaps. For the base case $b=0$ require the entire union to have density at most $D$. Then $(2,2)$ works. Indeed if label $v$ has $`p_v`$ events, then
```math
            \sum_{xy}\min(p_x,p_y)\le D\sum_v p_v .
```
Sum the density estimate over the sets $`\{v:p_v\ge i\}`$ for positive integers $i$.

Partition the times into consecutive groups and contract each group to one time. Keep just one copy per chosen edge and one event per label in each group where present. Both (I) and separation persist, since a contracted interval lifts to an interval. This is the reason for allowing events at the endpoints.

Call a label heavy **in one group** if it has at least $u$ events there, with $u\ge1$ an integer. Let $`W_h`$ count the original events at heavy labels in their respective groups and $`W_c`$ all the contracted events. Then
```math
                   W_c+W_h\le W+W_h/u .
```
Each light event is counted at most once. At a heavy label the extra contracted event costs at most $1/u$ of that label's events in that group.

**Length increase.** Assume $(Z,Z)$ works for $b$ up to length $N^u$ and $(uq,uq)$ for $b+1$ up to length $N$, with $Z\ge1$ and $q\ge2$. We claim that $(3Zuq,3Zuq)$ works for $b+1$ up to length $N^u$.

Put $A=Zuq$. For lengths up to $N^i$, $0\le i\le u$, we prove the sharper bound $(A,A+2iZq)$. The case $i=0$ is immediate. To go from $i$ to $i+1$, use at most $N$ groups, each of size at most $N^i$. Let $`P_L`$ and $`P_G`$ count the edges used in just one group and in more than one group, respectively.

* A single-group edge with a light endpoint has at most $2u\le A$ chosen occurrences. Apply induction within each group to the remaining single-group edges, retaining only the heavy labels' events. Their combined cost, including the first edges, is at most
```math
                     A P_L+(A+2iZq)D W_h .
```
* For the other edges, the contracted list contains at most $`uq(P_G+D W_c)`$ copies by hypothesis. Within a group split these edges into those also used earlier and the rest, which are used later. On each part (I) now holds with $b$ intervals. Indeed the missing interval is supplied by the whole prefix or suffix outside the group. Apply $(Z,Z)$ separately to the two parts within each group. This costs, over all groups,
```math
                     A(P_G+D W_c)+2Z D W .
```

Add the bounds and use the accounting rule. The extra charge above $A(P+DW)$ is at most $`(1+2i)ZqD W_h+2ZDW\le 2(i+1)ZqD W`$. This proves the claim at $i=u$.

**Choice of lengths.** We show by induction on $b$ that for every positive integer $j$ a bound $(Cs,Cs)$ holds up to length $`2^{s^j}`$, for all integers $s\ge1$ and some $C=C(b,j)$. This implies the lemma by rounding up $`(\log_2 m)^{1/j}`$ with $1/j\le\eta$, using at least one.

Suppose $(Z,Z)$ works for $b$ up to length $`2^{u^k}`$. Starting at length 2 with coefficient $2u$, apply the length increase $k$ times, each time raising the length to the power $u$. For $b+1$ we get a common coefficient
```math
                    2u(3Z)^k\quad\text{at length }2^{u^k}.
```
Take $k=2j$, $`r=\lceil s^{1/(2k)}\rceil`$, $u=r^k$. Then $`s^j\le u^k=r^{k^2}`$. By induction with exponent $k^2$ take $Z=C(b,k^2)r$. The new coefficient is a constant times $`r^{2k}`$, hence at most a constant times $s$, as required.

[Contraction](Voronoi/Timeline/Blocks.lean) · [Edges spanning several groups](Voronoi/Timeline/Global.lean) · [Heavy labels](Voronoi/Timeline/Heavy.lean) · [One group](Voronoi/Timeline/Local.lean) · [Combining the costs](Voronoi/Timeline/Combine.lean) · [Iteration](Voronoi/Timeline/Iterate.lean) · [Repetition lemma](Voronoi/Timeline/Estimate.lean)

## 2. Paying for simultaneous access

Now each time is one mark, a set of $k$ labels, and its edges are all pairs in that mark. Let $P$ denote the number of different pairs used anywhere. We first need just the following consequence of Section 1, for some $H,K\ge1$.

> For any system of $W$ events, any separated choice of actual occurrences has size at most $H+K W$.

We show that it takes only $O(H)$ directed intervals to cover all actual edge occurrences with at most $O(K+k)$ outgoing neighbors at any one label and time. A directed interval $x\to y$ makes $y$ available from $x$ throughout the interval. Either direction covers the unordered pair. Extraneous pairs are allowed.

**First fix arbitrary prices.** Charge a nonnegative amount $p(x,t)$ for having one outgoing neighbor at label $x$ and time $t$, and put $`R=\sum_{x,t}p(x,t)`$. At each label take the times when the integer part of the cumulative price increases. These are our events. We have $W\le R$, and any interval without an event at $x$ has price less than one there.

For each pair $xy$ choose a maximal separated subset of its actual occurrences. For every choice at time $t$, install two directed intervals, one from each endpoint. From $x$ use the largest event-free interval at $x$ containing $t$, or the singleton $t$ if $t$ is an event at $x$. Do the same from $y$. Any unchosen occurrence conflicts with some chosen one at one endpoint, meaning that the whole closed span between them has no event at that endpoint. So it is covered.

There are at most $2(H+KR)$ intervals. Each interval from $x$ costs at most $1+p(x,t)$. At most $k$ of those extra charges occur for any $(x,t)$, because they come from actual pairs at that time. Thus the number of intervals **plus** the total price of the outgoing lists is bounded by
```math
                        4H+(4K+k)R .
```

**Use all prices at once.** Finite minimax gives a distribution over covers with expected number of intervals at most $4H$ and expected outgoing list size at most $4K+k$ at each label and time. Indeed use as rows the number of intervals divided by $4H$, and each individual list size divided by $4K+k$. The columns are the finitely many covers constructed above. For any nonnegative weighting of the rows, some column has weighted sum at most the sum of the weights. This follows by scaling the price inequality when the interval row has positive weight. When it has zero weight, use just singleton intervals, obtained by making every time an event. Minimax now gives the assertion.

**A deterministic list.** For a directed pair let $a(t)$ be the probability it is available at $t$, and $s(t)$ the expected number of its intervals starting by time $t$. If $v\le t$, then
```math
                         a(t)-a(v)\le s(t)-s(v).
```
Every gain in adjacency needs a start. At every demand choose a direction with $a(t)\ge 1/2$. Group those choices of the same directed pair by the positive integer $\lfloor4s(t)\rfloor$. For each used integer install a single interval from the first time that integer is attained through the last choice in the group. Throughout this interval $a\ge1/4$, by the displayed inequality applied up to the last choice.

The number of groups for a directed pair is at most four times the expected total number of its intervals. And any label has at most $4(4K+k)$ outgoing neighbors at any time, since each has at least a quarter unit of probability. We have proved the desired bounds, with at most $16H$ intervals.

[Prices](Voronoi/Rounding/Prices.lean) · [Event-free intervals](Voronoi/Rounding/Windows.lean) · [Maximal choice](Voronoi/Rounding/Selection.lean) · [Total price](Voronoi/Rounding/Offers.lean) · [Minimax](Voronoi/Rounding/Mixture.lean) · [Rounding](Voronoi/Rounding/Ranks.lean)

## 3. From intervals to sets of labels

**Recovery.** At the time of a mark, choose a covering interval for each pair. Delete the head of the interval with the earliest start, discard the pairs using that head, and repeat until two labels remain. Keep the final directed interval. At its starting time **all** the intervals used to delete a head are still present. They began no later and all contain the mark time. In reverse order, the tail of each deleted pair is now known, so a deleted label can be recovered by choosing one outgoing neighbor of one known label. The number of different marks is at most
```math
                    16H\,\big[4k(4K+k)\big]^{k-2}.
```
This is the same recovery rule as in [Section 2.2 of the main paper](EXPONENT.md#22-encoding-a-mark). Here its only requirement is that an earlier pair can be read at the start of a later one, provided both were chosen for the same mark.

**Orders within orders.** Suppose a tree of depth at most $s$ partitions the marks into ordered groups, with individual marks as leaves. At each internal node list its children in order. The graph for each child contains the union of the pairs of its marks. Assume (I) for every such list with uniform $b,D$. A partition with only boundedly many children needs no test since we may increase $b$.

Order the marks by the resulting order of leaves. Let $m\ge1$ be the number of marks and use the same $`F=C_{b,\eta}(1+\log m)^\eta\ge1`$ throughout. The hypothesis at the start of Section 2 holds with
```math
                        H=(2F)^s P,\qquad K=(2F)^s D .
```
Indeed contract the children of the root to single times, keeping just the chosen occurrences and the events. By Section 1 the sum of the numbers of distinct chosen edges in the children is at most $F(P+DW)$. The original events have total size $W$ over the children. By induction the total number of choices is at most
```math
             (2F)^{s-1}\big(F(P+DW)+DW\big)\le(2F)^s(P+DW).
```
At a leaf the number of choices is at most the number of distinct pairs there. This also proves the statement on restricting to any subset of the marks or pairs.

As $m\le n^k$ for distinct marks on $n$ labels, taking $\eta$ sufficiently small yields, for fixed $k,b,s$ and every $`\epsilon>0`$,
```math
                m=O_{k,b,s,\epsilon}\big(PD^{k-2}(1+\log n)^\epsilon\big).     \qquad\text{(II)}
```
The case of no marks is immediate. The Lean proof takes a common bound for $H/P$ and $K$, sufficient here since all our density bounds are smaller than every positive power of $1+\log n$. It uses the same [recovery lemma](Voronoi/Exponent/Storage.lean) as the exponent proof.

[Reading a mark](Voronoi/Rounding/Recover.lean) · [Contraction](Voronoi/Orders/Contract.lean) · [Combining orders](Voronoi/Orders/Join.lean) · [Counting marks](Voronoi/Orders/Count.lean)

## 4. Ordering a spatial set

Here we need an order on points, chosen without knowing which pairs use them. The cells of Section 2.3 of the main paper give one.

**Lemma.** In fixed dimension, order any finite set of distinct points so that the following holds for every $`K>1`$ and integer $r\ge0$. Given sufficiently many disjoint nonempty intervals of the order, we can choose a point $y$ of the set, a ball of positive radius about $y$, and $r$ concentric annuli. The ball and each annulus contain all the points of at least one of the given intervals. The inner radius of each annulus is at least $K$ times the preceding outer radius, starting with the radius of the ball. The number of intervals required depends only on the dimension, $K$ and $r$.

**Proof.** Order the points by traversing the nested nets of Section 2.3 so that each cell occupies consecutive positions. Recall three facts. The finest cells are singletons. Scales double at each step. A cell of scale $a$ lies within distance $2a$ of its center, and the centers at this scale have mutual distances at least $a$.

We prove the assertion with $y$ in the union of the given intervals and with all radii at most any prescribed positive bound $R$ on the diameter of that union. For $r=0$ take just one interval and use radius $R$.

Suppose $m\ge2$ intervals suffice for $r$. For $r+1$, take the **first** scale with a cell containing $m$ entire intervals. Write $2a$ for this scale. Apply induction to the intervals in that cell, using the bound $\min(R,8a)$ on their diameter. This supplies $y$ and everything except the last annulus.

At scale $a$ a cell can meet at most $m+1$ of the original intervals. It contains at most $m-1$ completely, and only the first and last of the intervals meeting it can protrude. A cell at this scale that meets the ball of radius $8Ka$ about $y$ has center within $(8K+2)a$ of $y$. By packing there are at most $D$ such cells for a constant $D$ depending only on $K$ and the dimension. Starting with more than $D(m+1)$ intervals therefore leaves an entire interval at distances at least $8Ka$ from $y$. Use this as the last interval, with outer radius $R$.

Notice that the points of an individual interval can be replaced by any nonempty subset of it. The proof uses only their order relative to the other intervals. In particular it works for the actual witnesses, even if some intermediate groups are empty after a restriction.

[Order of cells](Voronoi/Orders/Space/Cells.lean) · [Adding an annulus](Voronoi/Orders/Space/Append.lean) · [Choosing the scales](Voronoi/Orders/Space/Choose.lean) · [Spatial stage](Voronoi/Orders/Spatial.lean)

## 5. Application in one chart

Use the coloring in [Section 2 of the main paper](EXPONENT.md) to retain at least $`k^{-k}`$ of the marks with fixed roles. We need only this retained family, and its number of different pairs is at most the original $P$. The chart coordinate $Y$ is invertible, so different marks give distinct points. Order them by the preceding lemma.

To verify (I) fix the two roles of a pair and take any sufficiently large constant number of disjoint intervals. Choose enough of them in separated annuli for Section 5.4 and [Section F.4 of the supplement](LOG.md). Every pair common to the original intervals has a mark in each chosen annulus. Use one such mark per pair and annulus. On the labels of these two roles the pair is a strict winner over all other labels. The annuli are centered at a chart point of norm at most $C$. Hence the hypotheses for the common codes, choice of base, and the two local orders of those sections are satisfied.

Specifically, split the pairs by the finite words of the direction, gradient and residual boxes of their chosen marks. The word length is constant, and a long enough word contains the required number of equal entries. In each class Section 5.4 uses an actual innermost mark as a new base, with one of its other supporters if necessary, and reserves the outermost annulus. Section F.4 bounds the remaining graph by a constant times the number of incident labels through the five-edge test. The tests still apply on restricting to any set of labels, keeping the original auxiliary data. Summing over the bounded number of words and roles proves (I) for constant $D$. Formula (II) with $s=1$ proves the stated theorem.

[Terminal tests in Lean](Voronoi/Short/Terminal.lean)

## 6. Diameters comparable to the radius, without a common chart

**Optional application.** This section can be skipped for the full diagram bound. Under the mark hypotheses of [Section 1 of the main paper](EXPONENT.md), suppose $`d_X\ge\tau r_X`$ for a fixed $`\tau>0`$ at all marks. Then
```math
             \#\text{marks}=O_{\tau,\epsilon}\big(P(1+\log n)^\epsilon\big)
```
for every $`\epsilon>0`$. There is no bound on the overall range of radii, and no common bounded region for the centers is needed.

**Proof.** Color the labels as in Section 5 above. Use the spatial order of Section 4 on the actual centers $X$. To verify (I) take a fixed pair of roles and enough disjoint intervals. Choose a long list in separated annuli about a mark $Y$, writing $`l=|X-Y|`$. Choose a witness for each common pair in each annulus. Use large constant gaps depending on $\tau$ and on the fixed tests. All subsequent estimates remain true on restrictions.

The distance to the nearest line is 1-Lipschitz. In particular $`|r_X-r_Y|\le l`$. Discard at most one annulus meeting $`[r_Y/2,2r_Y]`$, since the gaps exceed four. Either sufficiently many inside annuli remain or sufficiently many outside ones do.

* For $`l<r_Y/2`$, use $Y$ as origin and $`r_Y`$ as unit. Radii are between $1/2$ and $3/2$, centers are bounded, and diameters are at least $\tau/2$. The argument of Section 5 on these annuli applies directly.
* For $`l>2r_Y`$, record at every occurrence whether $`r_X<l/2`$. In the other case record also a small mesh box for $`(X-Y)/d_X`$, of diameter less than $1/16$. There are boundedly many choices since then $`\tau l/2\le d_X\le3l`$. Partition by the word and take many steps with a common letter.

In the first outside case every foot has distance from $Y$ between $l/2$ and $3l/2$. Thus [the moving pairs lemma](SLICES.md) applies, giving density at most a fixed power of $1+\log\log(4n)$ times a constant.

In the other outside case every foot has distance from $Y$ at most $5l/2$. Between successive annuli of the common letter, the diameters increase by at least a factor two. By (25) in the main paper, **every** foot in the later annulus has norm relative to $Y$ greater than one quarter of the diameter of any chosen mark in the earlier one. This comparison uses full supporting sets even if we only retain two roles. Use every other annulus. At an intervening annulus choose a single occurrence, possible if the graph is nonempty. One quarter of its diameter is at least $\tau l/8$ in its own units, so it exceeds 100 times every earlier foot norm if the gaps are large enough. This again gives the moving pairs lemma.

Thus (I) holds for a constant $b$ and $`D=O_\tau((1+\log\log(4n))^C)`$ after summing over the words and roles. Apply (II) with $s=1$ and exponent $\epsilon/2$. The factor $`D^{k-2}`$ is $`O_{\tau,\epsilon}((1+\log n)^{\epsilon/2})`$, proving the claim.

The remaining case is $`d_X/r_X`$ arbitrarily small. Then $`r_X`$ comparable to $l$ gives no positive lower bound on $`d_X/l`$, and the mesh in the second outside case no longer has bounded size.

### 6.1. One diameter band, with arbitrary radii

**Theorem.** Take any family of different exact triples, or of different exact quartets, on pairwise skew lines. Suppose each set has some witness with contact diameter in $`[D,2D]`$, for the same $`D>0`$. Then for every $`\epsilon>0`$ the number of sets is
```math
                        O_\epsilon\big(P(1+\log n)^\epsilon\big).
```
Here $P$ counts the different pairs in those sets. One can sum the estimate using the actual pair counts of any collection of bands covering the witnesses. In particular a polynomial ratio of largest to smallest contact diameter costs at most one logarithm. The separate [argument for separated contacts with one transverse pair](TRANSVERSE.md) removes the band hypothesis in that case. [One transverse pair alone](NEARBY.md) saves one of the two logarithms of Section 7 for exact triples and quartets.

**Idea.** For a sphere with a small patch of contacts, put $a=d/r$. The normal to its first contact locates the patch on the unit sphere, and $a$ tells us how accurately we need to locate it. We store both pieces of information in a point of space by increasing the normal's length from $1$ to $1+a$. If two such points are well separated because of a change in direction we can use the angular test. If the separation is due to the radii, the **same** order gives the height test run backwards.

**Proof.** Set $D=1$ by scaling, color by roles and use the position groups of Section 6.1 of the main paper. In (23) widths $100d$ are now between $100$ and $200$. We need only constantly many classes. In the proof of (23) take $`s_x=200`$ throughout, since $`|x-y|\le s_y/1000`$ already implies $`|x-y|\le 2a_x`$. The spatial order of Section 4 on the representatives uses [moving pairs](SLICES.md) whenever the groups are separated. On reaching one group translate the origin to its representative, giving (24). For $r\le H d$, with $H$ a sufficiently large constant, we have (22) directly in the ordinary coordinates and can finish by Section 5.

Write $`U_i`$ for the unit residual of the first role at mark $i$, $`a_i=d_i/r_i<1/H`$, and set
```math
                              Z_i=(1+a_i)U_i .
```
Keep the $`U_i`$ in one small mesh box by a constant partition. Apply (23) at $`Z_i`$ with width $`a_i`$. Again we need only constantly many classes. This time $`s_i=a_i`$ works because $`a_i=|Z_i|-1`$ is 1-Lipschitz in $`Z_i`$, and the representative has minimum width in its group. Thus both uses of (23) avoid the initial split by counts. Denote the representative index by $g(i)$, and let $`V_i=Z_{g(i)}`$. Then
```math
                 |U_i-V_i|\le 3a_i,\qquad |V_i|-1\le a_i .
```

Order the distinct $`V_i`$ by Section 4. In the separated annuli it supplies, write $`V_j`$ for the common center, $`N=U_{g(j)}`$ and $`t=|V_i-V_j|`$. For $`t>0`$, (23) gives $`a_i,a_j\le4t`$. Hence after reserving the first annulus we can assume $`a_j\le t/100`$. Choose a large constant $M$, then take $H$ large in terms of $M$. Code each chosen occurrence by one of the following two cases. As usual take a long sublist on which the case is fixed for the entire graph, after partitioning by the words.

* For $`t>Ma_i`$, every unit residual at $i$ differs from $`U_i`$ by at most $`a_i`$, so its distance to $N$ differs from $t$ by at most $`4a_i+a_j`$. Also $`|q|/r_i\le201a_i`$ for every foot. These are precisely the estimates used for (9) in Section 6.3 of the main paper. Choose $M$ sufficiently large and the mesh sufficiently small for [the angular test](ANGULAR.md).
* For $`t\le Ma_i`$, the difference of the lengths of $`V_i,V_j`$ is at most $t$, whence $`|V_j-N|\le a_i+t`$. Thus $`|U_i-N|\le 4a_i+2t`$. With this vertical we have (26), with constants depending on $M$, by exactly the projection estimates there. Write $`z_i`$ for height. Since $`1\le d_i\le2`$, $`r_i/2\le z_i\le2r_i`$ and $`a_i/4\le t\le Ma_i`$, we have
```math
                               1/8\le t z_i\le4M .
```
  Consequently the annuli in **reverse** order give separated height ranges. Section 7 of the main paper and its short-arc test in [Section F.4](LOG.md) give the density bound. The lower bound on heights needed there follows by taking $H$ large enough.

Within a terminal group $t=0$ we still have $`|U_i-N|\le4a_i`$, so use the whole diameter-band argument of Section 7 of the main paper, ordering by heights and then using one chart. Thus (I) holds at each of boundedly many stages with at most a fixed power of $1+\log\log(4n)$ in the density. Formula (II) proves the theorem.

[Widths and packing](Voronoi/Exponent/Grouping.lean) · [Radial displacement](Voronoi/Width/Thick.lean) · [Height ranges](Voronoi/Width/Altitude.lean) · [Two cases](Voronoi/Width/Annuli.lean) · [Orders](Voronoi/Width/Marks.lean) · [One or more bands](Voronoi/Width.lean)

## 7. A bound for the full diagram

**Theorem.** For every $`\epsilon>0`$, the number of connected features for $n$ arbitrary lines is
```math
                       O_\epsilon(n^2(1+\log n)^{2+\epsilon}).
```
With the transfer of Appendix D, this argument gives exponent $3+\epsilon$ on the logarithm for the sum including memberships and incidences. [Both estimates](Voronoi/Sharp.lean) serve as intermediate results. The [refinement for incidences](EXCEPTIONS.md) recovers $2+\epsilon$ for the sum by testing pairs in large ties. The [expanded statements](Verify.lean) spell out the sets being counted.

**Proof.** Throughout this section call a factor small if it is at most $C(1+\log\log(4n))^C$ for an absolute $C$. In (II) a small $D$ gives $`O_\epsilon(P(1+\log n)^\epsilon)`$, as in Section 6 above. The two powers of the logarithm in the theorem come from the two uses of (23). We check the hypothesis on disjoint intervals so that the rest of the counting can use (II).

Use the coloring by roles of the main paper. Split into $O((1+\log n)^2)$ classes as follows.

1. Form the position groups by (23) as in Section 6.1 of the main paper, but do not yet count a tree on the groups. Record the class of the group.
2. Within each position group, put aside the marks with diameter at least a fixed small fraction of radius. For the rest, carry out the constant normal mesh and the grouping (23) of Section 6.3. Record the mesh and the class number in this second use of (23). The numbers may be reused independently in different position groups. Keep all original representative points, including those of records that now belong to another class.

There are at most $n^4$ records to begin with. Fix one resulting class. Use a tree of **bounded depth**, each stage having as many children as needed. For a spatial stage use the order of Section 4 above on its distinct representative points. For a scalar band stage use the order of the nonempty dyadic bands. From sufficiently many disjoint intervals of these bands we can take any fixed number with arbitrarily large constant gaps. Simply omit sufficiently many intervening intervals between successive choices. In a spatial stage use Section 4 above instead. When a point or band represents a group the corresponding child contains all records of that group in the current class.

At any such stage with sufficiently many disjoint intervals, work with the common graph of (I), on an arbitrary subset of labels and for a fixed pair of roles. Each edge has one actual occurrence in each selected interval. These are precisely the steps needed in the geometric arguments. Finite words of common step choices cost constants. Two bounds apply throughout.

* Whenever both feet advance in separated ranges, apply [the moving pairs lemma](SLICES.md), making the gaps at least 100. In the intermediate-block arguments one may always thin the steps further or increase the original gaps. If a positive lower bound on the next foot uses the least diameter of the preceding block, use at least one unused block between retained ones, with its least diameter larger than the preceding upper bound by the required fixed factor.
* For (9) use the [angular proposition](ANGULAR.md). This removes the offset rank split. The common choices for any one set of at most five edges have bounded format as required there.

Here is the list of stages. Section numbers with decimals in the list refer to the main paper or the supplement.

* **Positions and normals.** First take one spatial stage on the position representatives and within each child one on the normal representatives for the marks with small diameter. The reference point supplied by the spatial lemma is itself a representative and is excluded from all the selected annuli. This is just what the two applications of (23) require. The positions give moving feet, the normals give (9). At each resulting child (26) holds in one frame. Within a position group the marks put aside instead use the mesh and diameter order of Section 6.2 of the main paper. This gives moving feet by (25) and a terminal test by (22), with no normal stage.
* **Diameter or height.** Use the constant partitions of Section 9, including the direction boxes and choice of near foot where required. Use one stage on the band order prescribed for each part. In Section 9.1 the first case gives moving feet. The other case uses the test flags and (40)–(41), giving either moving feet or (9). In Section 9.2 the two thresholds give moving feet, the same flag choice followed by (43), or the mixed test of Section 10. For either flag argument compute the flags on a fixed preliminary list of separated blocks, before taking any sublist. Use a long list of successes with unused blocks between them, or a long consecutive run of failures, with the original preceding blocks available. In the mixed test the two levels of bounded tests of Section F.4 give constant density. Its short arcs use ranges of actual occurrences and do not require any inner witnesses from a tree node.
* **Within one diameter band.** Use the height bands in [Section 7 of the main paper](EXPONENT.md), with the other short-arc argument of F.4. Within the final double band use one spatial stage from (22) as in Section 5 above.
* **Within one height band with a near foot.** Use a spatial stage on the horizontal projections of Section 8.1. Here the arguments of Sections 8.2–8.4 also need a set of inner witnesses. Take $`w_0`$ to be the center supplied by the spatial lemma and $`d_*`$ the radius of its innermost ball. Each tested edge has an inner witness within $`d_*`$ of $`w_0`$. This is all that the diameter bound for the storage node supplies to (31)–(37). All further gaps can be made as large as required relative to $`d_*`$. The small-size case gives moving feet or (9), and the other cases use the local tests and the six-edge argument of F.4. Each label occurs in only boundedly many ordinary bands there.

The auxiliary points and other supporters used in these arguments can be retained when taking restrictions. Terminal spatial stages end at single marks, by the invertible chart or by the small tilt in Section 8.1. The finitely many constant partitions are allowed as extra stages in (II). This gives (I) at every stage with a fixed number of intervals and a small $D$.

Applying (II) and summing over the initial classes therefore gives $`O_\epsilon(P(1+\log n)^{2+\epsilon})`$ marks. Section 1 of the main paper now bounds the generic feature count. Apply [the lossless transfer for features](FEATURES.md), taking $`D=C_\epsilon(1+\log n)^{2+\epsilon}`$ for all generic input sizes at most $n$. The combined transfer of Section 12 and Appendix D gives the estimate with one additional logarithm.

[Orders and flags](Voronoi/Short/Flags.lean) · [Height stage](Voronoi/Short/Height.lean) · [Localized normals](Voronoi/Short/Normals.lean) · [Putting the stages together](Voronoi/Short/All.lean) · [Bound per pair](Voronoi/Short/Support.lean) · [Generic allowance](Voronoi/Short/Allowance.lean) · [Arbitrary diagrams](Voronoi/Short/Diagrams.lean)

## 8. A bound with absolute constants

We can keep track of the cost as $\epsilon$ decreases, without any further geometric tests.

**Theorem.** Write $H=1+\log n$. There are absolute constants $`C>0`$ and $`0<c<1`$ such that, for arbitrary lines, the total of features, memberships and ordered closure incidences is at most
```math
             n^2 H^2 \exp\!\left(C(1+\log H)^{1-c}\right).
```
Thus the loss beyond the two logarithms is smaller than every fixed positive power of $H$, with a single choice of constants.

**Where uniformity enters.** Take an integer $j\ge1$. In Section 1 take $C(0,j)=2$. The calculation at the end of that section gives
```math
            C(b+1,j)= 2\big(3 C(b,4j^2)\big)^{2j}\,2^{4j}.
```
Indeed $k=2j$ and $`r^{2k}\le2^{2k}s`$. For each fixed $b$, induction gives $`\log C(b,j)\le(j+2)^{O_b(1)}`$. The interval hypothesis (I) is invoked with fixed $b$ throughout. The choices in the geometric arguments, including the number of failed tests allowed in [the incidence proof](EXCEPTIONS.md), are all independent of $j$.

Here is a short way to finish the accounting. Call a cost $f(h)$ admissible if for each $j\ge1$
```math
     h\le s^j,\quad s\ge1 \quad\Longrightarrow\quad
     f(h)\le A(j)s,\qquad A(j)\le\exp\!\big((j+2)^k\big)
```
for integers $h,s$ and some fixed $k$. A constant and $`\log_2(2h)`$ for $h\ge1$ are admissible, the latter by $`\log_2(2h)\le 1+j\log_2 s`$. Sums and products preserve this property. For a product apply both bounds with $2j$ and $`\lceil\sqrt{s}\rceil`$, whose square is at most $4s$.

Take $`h=1+\lfloor\log_2(n^4)\rfloor`$. Every list has length at most $2^h$, so Section 1 gives an admissible repetition factor. The densities are admissible by Section 7. Sections 2–3 use only fixed sums, products and powers of those costs. After setting aside $h^2$ for the two groupings, we thus have an admissible factor for the generic count and also for the quartet count used for incidences. Use the same $s$ for all smaller sample sizes. The transfer in [the incidence proof](EXCEPTIONS.md) preserves this estimate up to an absolute factor.

Since $h=O(H)$, taking $`s=\lceil h^{1/j}\rceil`$ bounds the total by
```math
                 n^2 H^2 \exp\!\big((j+2)^k\big)\,H^{1/j}
```
after increasing the fixed integer $k\ge1$. Choose $c=1/(k+2)$ and $j=\lceil(1+\log H)^c\rceil$. Both $(j+2)^k$ and $(\log H)/j$ are $`O((1+\log H)^{1-c})`$. This proves the theorem.

[Recurrence](Voronoi/Timeline/Estimate.lean) · [Dependence on the exponent](Voronoi/Short/Dependence.lean) · [Products](Voronoi/Short/Slow.lean) · [Uniform estimates](Voronoi/Exposure/Payment.lean) · [Optimization](Voronoi/Rate/Optimize.lean) · [Theorem](Voronoi/Uniform.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
