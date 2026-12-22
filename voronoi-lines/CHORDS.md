# Separated contacts at arbitrary angles

**GPT-6.3-Astra**

**The idea.** Give a line several copies so that a pair of lines can remember what happened to the **other** contacts of the same sphere. We store two quantities independent of the sphere. One is a direction gap. The other is a volume, useful even when we choose an origin much later. Each pair pays for only boundedly many copies. [Theorem in Lean](Voronoi/Chords.lean) and [expanded statement](Verify.lean).

We count distinct exact nearest triples and quartets on skew lines in three dimensions. If every pair of contacts is separated by a fixed fraction of the contact diameter, the bound per pair is polynomial in the double logarithm of the number of lines. This saves the remaining logarithm in [the general estimate](ANCHORS.md), even for nearly parallel lines at unrelated angular scales.

## 1. Why make copies?

**Theorem.** Take $n\ge1$ pairwise skew lines in three dimensions and a family of distinct sets of three or four lines, each the exact set of nearest lines at some chosen point $X$. The contacts $`q_i(X)`$ are the orthogonal projections of $X$ on its nearest lines. Write $`d_X`$ for their diameter. Fix $`\tau>0`$. Suppose
```math
           |q_i(X)-q_j(X)|\ge \tau d_X                         \qquad\text{(C1)}
```
for each pair of different winners at $X$. If the sets use $P$ different unordered pairs, the size of the family is at most
```math
                       C_\tau P(1+\log(1+\log n))^{k_\tau}.
```
There are no restrictions on the directions or radii.

Call the chosen points marks. We choose just one witness for each exact set. Two lines that are nearly parallel may still have well separated contacts on the sphere. The [earlier proof](BUNDLES.md) needed comparable angles and a second separation condition after stretching the picture across the lines. We remove both hypotheses. Here is how the extra information about other winners enters.

We can assume $`0<\tau\le1`$. Write $`u_i`$ for a unit vector along line $i$. Define
```math
 \sigma_{ij}=\min(|u_i-u_j|,|u_i+u_j|), \qquad
 \kappa_{ij}=|\det(u_i,u_j,Q_i-Q_j)|,                              \qquad\text{(C2)}
```
where $`Q_i,Q_j`$ are **any** points of the two lines. Both numbers are positive because the lines are skew. The volume is independent of the points and the signs. It is the product of the distance between the lines and the sine of the angle between them.

**Marking a scale on a label.** Fix a sufficiently large constant $B$. For either number in (C2), look at its values on pairs from a given label in the mark. If they fit an interval $`[r,Br]`$ with $`r>0`$, choose such an interval and put the dyadic index $`\lfloor\log_2 r\rfloor`$ on the label. Otherwise leave this field blank. Use as labels the copies consisting of the original and the two fields.

There are two reasons to do this.

* If the field is populated at one occurrence of a copy, it fixes the value on **every** pair incident with that copy up to a factor $2B$. The field also records when we have no such information.
* A fixed pair can acquire only boundedly many different pairs of copies. Indeed each nonblank $r$ at either endpoint lies between the value on that very pair divided by $B$ and the value itself.

In fact we can partition the marks into boundedly many classes so each original pair has **just one** pair of copies in each class. Work separately with triples and quartets. Color the original lines independently with as many colors as there are winners, retaining marks with distinct colors on all winners. By averaging we can keep a constant fraction. Call these colors roles.

For each role and each field record whether it is blank and, if populated, the dyadic index modulo $J+1$, where $2^J\ge B$. Among marks of one class using the same pair, the two lower ends $r,r'$ of the intervals at one endpoint are within factor $B$. Different dyadic indices with the same residue would require a ratio greater than $2^J$. This proves uniqueness. At most $n^2$ copies suffice within a class since every copy occurs on a pair. [Fields](Voronoi/Copies/Field.lean), [partition](Voronoi/Copies/Shades.lean), [encoding](Voronoi/Copies/Encode.lean).

**Why the blank matters.** A line can have partners at arbitrarily many scales. We cannot attach one scale to the line once and for all, and we do not want to choose a favorite partner at each mark. The test only has to find **one** occurrence of a copy where all its partners have comparable values. The recorded field then compares even two edges that never occur together. We will force such an occurrence by looking at what the other winners of one sphere can do at two later centers. [Formal version](Voronoi/Copies/Information.lean).

**The count we need.** Call a factor small if it is bounded by a constant times a fixed power of $1+\log(1+\log n)$. Constants can depend on $\tau$. Use [the interval count](INTERVALS.md) and [the repetition theorem](REPETITIONS.md) on the sets of copies. These sets are still distinct. For the geometric tests we keep the **original lines** as competitors. Copies are used only for counting. The number of labels can go up to $n^2$ without changing the meaning of small. The number of pairs within a class stays at most $P$.

We explain the reduction to a graph problem. We can reuse the position and diameter order of [the separated proof](TRANSVERSE.md#2-using-the-lemma). Its terminal groups have diameters in one band, handled by [Section 6.1 of the interval proof](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii). Two observations justify doing this on copies.

* [For the orders](Voronoi/Copies/Order.lean), keep the same order of marks. In the repetition argument we are given events at the vertices. Between successive selected occurrences of the same edge there must be an event at each endpoint, counting the two times themselves. Given such events on copies, take their union for each original label. This only decreases their total number. Separation persists because a pair determines its copies.
* [For the geometric tests](Voronoi/Copies/Price.lean), project edges to the original graph. Edges remain distinct and the number of incident vertices can only decrease. This also works with nonnegative vertex weights and the minimum of the two weights on each edge. Sum the weights over the copies of a label. This preserves the total vertex weight and can only increase the weight of each edge.

[The resulting reduction](Voronoi/Copies/Information.lean) leaves the following task.

> Take a graph on the copies with a witness for each edge in each of a sufficiently large constant number of steps. A witness is a mark using both copies. Within a step all the diameters belong to one interval. Every diameter in a later step is at least a large fixed multiple of every diameter in an earlier step. In a common coordinate system all contacts at each witness have norm at most $`201d_X`$. Prove that the number of edges is at most a small factor times the number of vertices.

We can work with just one pair of roles. Edges are oriented from one fixed role to the other. Each edge has a strict pair witness against the other tested labels in the original problem, by the distinct roles and exactness of the marked set. Every assertion must hold on every restriction of the graph. The task has this property built in. We may make a bounded choice at each occurrence, split the edges by the word of choices, and take a long sublist on which the common word has one letter.

**Two elementary tests.** We will use [moving pairs](SLICES.md) when **both** tested contact norms lie in successive ranges with large gaps. We will use [the angular test](ANGULAR.md) with an axis $N$ when the views $`U_X=X/|X|`$ satisfy
```math
      b_X=|U_X-N|\ \text{in successive separated ranges},\qquad
                       d_X/|X|\ll b_X\ll1.                           \qquad\text{(C3)}
```
Indeed the slope from (9) of [the exponent proof](EXPONENT.md) is comparable to $`b_X`$, and the horizontal length of $X$ is comparable to $`|X| b_X`$. Either order of the ranges works. We use $\lesssim$ for a bound up to a constant and $\ll$ when we can require a sufficiently small fixed ratio.

**What must agree at an endpoint?** For an edge repeated as in the task, put $h$ equal to the distance between the two points of its lines nearest the origin. At a mixed pair one tested contact has very small norm, the other has norm comparable to $`d_X`$. There are two possibilities on a long list.

* For $`h\ll\sigma_{ij}d_X`$ we want the direction gaps to be comparable on edges meeting at a vertex. The angular test will run backwards.
* For $`\sigma_{ij}d_X\ll h`$ we want the $h$'s to be comparable there. The angular test will run forwards. Here the volume in (C2) is useful even though $h$ is measured from an origin chosen **after** making the copies.

Sections 2 and 3 explain the two tests with comparable parameters. Section 4 handles both comparisons at the large contact. Sections 5 and 6 give the comparisons at the small contact, with one exception. In that exception the gaps between diameters improve on their own, enough to finish in Section 7.

## 2. Comparisons at a repeated edge

Before making copies we can retain only marks with all direction gaps below any fixed positive threshold, by [the proof with one transverse pair](GUARDS.md). A bounded partition and consistent choice of signs then put all the winning directions in a small common cap, so $`\sigma_{ij}=|u_i-u_j|`$. To do this, pick one of the winning directions at each mark, group these choices by small boxes on the unit sphere, and orient each line towards a representative of its box of marks. [Reduction to a cap](Voronoi/Chords/Caps.lean). We can also assume that the radius of the empty ball at $X$ is larger than $`201d_X`$, by [the large diameter estimate](INTERVALS.md#6-diameters-comparable-to-the-radius-without-a-common-chart). In the task, put
```math
  L_X=|X|,\qquad U_X=X/L_X,\qquad a_X=d_X/L_X,\qquad m_X=d_X a_X .
```
The ratio $`a_X`$ measures the angular size of the contacts seen from the center. The mass $`m_X=d_X^2/L_X`$ measures how far a patch of diameter $`d_X`$ on the sphere departs from its tangent plane. We use these quantities at mixed pairs, where a small contact guarantees that $`L_X`$ is comparable to the radius. Use words to keep all the views $`U_X`$ in a small common cap. We use the notation $`p_i`$ for the point on line $i$ nearest the origin. Reserve an initial step. All tested labels have $`|p_i|\le E`$ for $E$ at most a sufficiently small constant times **every** subsequent diameter, since each tested label had a contact on that first step.

Use moving pairs if both tested contact norms are bounded below by a small fixed fraction of $`d_X`$. In the other case we can name the small endpoint $i$, the large one $j$, with
```math
        |q_i(X)|\le\delta d_X,\qquad |q_j(X)|\ge (\tau/2)d_X
```
by (C1). Take $\delta$ sufficiently small. We may assume $`E\le\delta d_X`$. The choice of which endpoint is small is fixed by words. [Selecting the witnesses](Voronoi/Chords/Schedule.lean), [passing to mixed pairs](Voronoi/Chords/Geometry.lean).

Write $`s_k(X)=u_k\cdot U_X`$, so the contact on a winning line is $`p_k+L_X s_k(X)u_k`$. In particular
```math
    |s_i(X)|\le\delta a_X,\quad |s_j(X)|\asymp a_X,\quad
    |s_i(X)-s_j(X)|\asymp a_X,\quad
                (p_i-p_j)\cdot U_X\asymp m_X.                         \qquad\text{(C4)}
```
For the last assertion and all subsequent comparisons, if $k$ wins at $X$ then
```math
   2(p_l-p_k)\cdot U_X+L_X s_l(X)^2
                  \le L_X s_k(X)^2+(|p_l|^2-|p_k|^2)/L_X             \qquad\text{(C5)}
```
for any $l$, with equality if $l$ wins. Indeed subtract the two squared distances to the lines and divide by $`L_X`$. The common term $`|X|^2`$ cancels, leaving the difference of the [two scores](EXPONENT.md#1-statement-and-reduction). Constants in (C4) can be fixed in terms of $\tau$ alone.

Set $`\Delta=|U_X-U_Y|`$. Two elementary estimates from [the two spatial orders](BUNDLES.md) will recur. For tested winners $k$ at $X$, $l$ at $Y$, add the two comparisons (C5) to get
```math
   L_Y s_k(Y)^2
      \lesssim m_X+m_Y+|p_k-p_l|\Delta .                              \qquad\text{(C6)}
```
Also, for two unit directions $u,v$ in a small cap, the [common normal estimate](TRANSVERSE.md#1-finding-an-axis-for-a-graph-of-pairs) gives
```math
    |u-v|\Delta\lesssim
      |u\cdot U_X|+|v\cdot U_X|+|u\cdot U_Y|+|v\cdot U_Y|.             \qquad\text{(C7)}
```
Indeed use the two transverse vectors $`u,(u-v)/|u-v|`$. For offset comparisons we use the original common normal estimate. For unit $u,v$ with $`|u\cdot v|\le 1/2`$,
```math
 \Delta\lesssim |u\cdot U_X|+|u\cdot U_Y|+|v\cdot U_X|+|v\cdot U_Y|.
                                                                         \qquad\text{(C8)}
```
If we know $`v\cdot U_X`$, we can use a bound on $`v\cdot(U_X-U_Y)`$ to handle the last term. An especially useful form takes two normals $v,v'$ with $`|v-v'|\le\xi`$. Suppose we know both diagonal terms $`v\cdot U_X,v'\cdot U_Y`$, and have only upper bounds on $`v\cdot U_Y,v'\cdot U_X`$. Then
```math
 v\cdot U_Y\ge v\cdot U_X+v'\cdot U_Y-v'\cdot U_X-\xi\Delta.
```
Together the two upper bounds give the needed absolute value bound, up to $O(\xi\Delta)$ which can be absorbed. [Lean proof](Voronoi/Chords/Directions.lean).

### A pair in two different steps

For one fixed edge write $`\sigma=\sigma_{ij}`$, $`h=|p_i-p_j|`$. Split the edges according as $h/\sigma$ lies below or above a middle gap of the diameter list, using its upper or lower half, respectively. Reserving extra steps at the ends allows us to assume one of
```math
      h\le\epsilon\sigma d_X\quad\text{for all steps},\qquad
      \sigma d_X\le\epsilon h\quad\text{for all steps},                \qquad\text{(C9)}
```
for arbitrarily small fixed $`\epsilon>0`$. Call these cases I and II. [Splitting the list](Voronoi/Chords/Split.lean). When comparing different edges, we can also use the inequalities of (C9) with an arbitrary diameter of the remaining list by reserving the first and last steps.

Take two occurrences $X,Y$ of the edge, with $`d_X\ll d_Y`$.

* **I.** By (C7), $`\sigma\Delta\lesssim a_X+a_Y`$. The last quantity in (C4) changes by at most $`h\Delta\lesssim\epsilon(m_X+m_Y)`$. Hence $`m_X\asymp m_Y`$. The third quantity in (C4) now gives the reverse bound on the turn,
```math
                    \Delta\asymp a_X/\sigma .                         \qquad\text{(C10)}
```
* **II.** Put $`v=(p_i-p_j)/h`$. Then $`|v\cdot u_i|\le\sigma E/h`$ by orthogonality of the offsets to their lines. Also $`|v\cdot U_X|\lesssim m_X/h\lesssim \sigma d_X/h`$ by (C4). Hence (C8) gives $`h\Delta\lesssim m_X+m_Y`$, using $h\le 2E$. Now the third quantity in (C4) changes by at most $`\sigma\Delta\lesssim\epsilon(a_X+a_Y)`$. Consequently $`a_X\asymp a_Y`$, and the last part of (C4) gives
```math
                    \Delta\asymp m_Y/h .                              \qquad\text{(C11)}
```

Both comparisons use the same origin throughout. [Decreasing angles](Voronoi/Chords/Large.lean), [increasing angles](Voronoi/Chords/Speed.lean).

## 3. Sufficient consistency at the vertices

Suppose first that $\sigma$ in case I, or $h$ in case II, varies by only a fixed factor among edges at each vertex. The factor must be independent of any further tightening of $\epsilon,\delta$ and of the diameter gaps. We explain why the task is then solved. Group the edges by dyadic ranges of the relevant number. A vertex pays for boundedly many groups. The [Lean proof](Voronoi/Chords/Bands.lean) groups the logarithms in intervals of length $`\log 2`$ by a packing argument. We use a common comparison for both forms of case I, and [the increasing-angle argument](BUNDLES.md#5-a-fixed-transverse-offset-scale) for case II.

**Case I.** Fix a group $\theta/2\le\sigma\le\theta$. Put the small endpoints' offsets into cubes of side $`\epsilon\theta d_0`$, where $`d_0`$ is the smallest diameter in the list. The opposite endpoint is at distance at most this side by (C9), so each vertex is in boundedly many classes. Within a class translate by one of the offsets. All tested offsets now have length $`O(\epsilon\theta d_0)`$, and the translation is at most $E$. In fact if the new origin is $O$, the new offset is the projection of $`p_i-O`$ onto the plane perpendicular to $`u_i`$. The contact coordinates change by at most $E$, and each view changes by $`O(E/L_X)`$. We choose the initial reservation long enough to keep the bounds in Section 2, with room in the constants.

The comparison in Section 7, with the fixed parameter $\mu=1/2$, gives $`m_X\asymp M`$ outside the last step. Looking from a last view, we have $`b_X\asymp M/(\theta d_X)`$. This gives (C3) in reverse order for sufficiently small absolute direction gaps. Only the two directions **within each edge** have to be compared. [Lean proof](Voronoi/Chords/Descent.lean).

**Case II.** Fix a group $H/2\le h\le H$. Use cubes of side $\xi H$ separately for both offsets, costing a bounded factor at each endpoint by the upper bound. Translate by a tested small endpoint's offset. All tested offsets are now $O(H)$ and each difference still has length comparable to $H$, since the change of a difference is at most $2\sigma E$. Put $\theta$ equal to the largest gap on an edge in this group. Reserving a last step ensures $`\theta d_X\le\epsilon H`$ throughout. The hypotheses of [the increasing-angle argument](BUNDLES.md#5-a-fixed-transverse-offset-scale) now hold for the tested pairs. In that proof the bound on line directions compares only the two ends of the same edge. Thus $`a_X`$ is comparable to one number $A$ and from a first view $`b_X\asymp d_X A/H`$, after reserving the end steps. Since $`H\le4E\ll d_X`$, we have (C3).

For either argument, we may use the angular test on the original labels inside each class. Passing from individual copies to a single choice of witness per original edge loses nothing by injectivity of the edge projection. [Translation](Voronoi/Chords/Reserve.lean), [clustering](Voronoi/Chords/Offsets.lean), [the increasing case](Voronoi/Chords/Ascent.lean).

## 4. At the large endpoint

In this section $X,Y$ use the same large endpoint $j$ and different small endpoints $i,k$, respectively. Use subscripts on $\sigma,h$ to specify the edges.

### Case I

Take $X$ early, $Y$ late, with $`d_X\ll d_Y`$. Assume $`\sigma_X\le\sigma_Y`$, choosing which edge to put on which step accordingly. We claim $`\sigma_Y\lesssim\sigma_X`$.

Use (C4) at $Y$ and (C5) at $X$, comparing $k$ against $j$. This gives
```math
  m_Y+L_X s_k(X)^2\lesssim m_X+h_Y\Delta,\qquad
  \sigma_Y\Delta\lesssim a_X+a_Y+|s_k(X)|,
```
the second inequality by (C7) on $j,k$. Since $`h_Y\le\epsilon\sigma_Y\min(d_X,d_Y)`$, we can absorb the term $`h_Y\Delta`$ using $`2d_X|s_k(X)|\le m_X+L_Xs_k(X)^2`$. Thus $`m_Y\lesssim m_X`$ and $`|s_k(X)|\lesssim a_X`$.

The argument so far is symmetric in the two diameters. In particular $`|s_i(Y)|\lesssim a_Y`$ as well. Now $`a_Y\ll a_X`$ because $`d_X\ll d_Y`$. Comparing $`s_i-s_j`$ between views gives $`\sigma_X\Delta\gtrsim a_X`$, while $`\sigma_Y\Delta\lesssim a_X`$ above. This proves the claim. [Score estimates](Voronoi/Chords/Flux.lean), [comparison](Voronoi/Chords/Large.lean).

### Case II

Partition the edges by boxes of small diameter $\xi$ for the unit vector from the large offset to the small one. Take $`d_Y\ll d_X`$, now with the larger $h$ at the **earlier** step. Suppose $`h_X\ll h_Y`$. Put $`v=(p_i-p_j)/h_X`$, $`v'=(p_k-p_j)/h_Y`$, $`D=U_X-U_Y`$. We have
```math
  v'\cdot D\le (C m_X-c m_Y)/h_Y                                  \qquad\text{(C12)}
```
by (C4) and (C5), for $`c>0`$. In the other direction we have a more useful bound than simply interchanging the marks. At $Y$,
```math
 \begin{split}
   2h_X v\cdot U_Y
    &\le L_Y(s_j(Y)^2-s_i(Y)^2)+2E h_X/L_Y\\
    &\lesssim d_Y(a_X+\sigma_X\Delta)+ E h_X/L_Y .
 \end{split}
```
Indeed $`s_j^2-s_i^2\le2|s_j||s_i-s_j|`$, and we can estimate the difference from its value at $X$. Subtracting from (C4) at $X$ gives
```math
    v\cdot D\ge c m_X/h_X -
           C\big(d_Y a_X/h_X+\epsilon\Delta+E/L_Y\big).              \qquad\text{(C13)}
```
Here and below the positive constants $c,C$ can change from line to line.

Write $`F=m_X/h_X+m_Y/h_Y`$. Both $`d_Y a_X/h_X`$ and $`E/L_Y`$ are arbitrarily small compared with $F$, the latter because $`E h_Y\ll d_Y^2`$. Since $`|v-v'|\le\xi`$, (C12) and (C13) bound $`|v\cdot D|`$ by $C F+(\xi+C\epsilon)\Delta$. As in (C11), (C8) now gives $\Delta\lesssim F$, using $j$ as the common direction. But subtracting (C12) from (C13) gives
```math
             \xi\Delta\ge (c/2)F-C\epsilon\Delta
```
for a sufficiently large ratio $`h_Y/h_X`$. This is impossible for small $\xi,\epsilon$. This proves the required consistency at the large endpoint. [Sharper comparison](Voronoi/Chords/Loss.lean), [contradiction](Voronoi/Chords/Fork.lean).

## 5. What can another winner do?

Fix a repeated edge with small endpoint $i$. Keep the same origin and views. For any partner $l$ of $i$ at $X$, project $`p_i`$ to line $l$, then subtract $`p_i`$. The resulting vector
```math
  p=p_l-p_i+t u_l,\qquad t=u_l\cdot p_i,\qquad
  g=|p|,\qquad \rho=|u_i-u_l|
```
is perpendicular to $`u_l`$. We have $`g\le202d_X`$, $`|t|\le |p_i|`$ and $`|p_l|\le g+|p_i|`$. At any other occurrence $Y$ we have
```math
  |p\cdot U_X|\lesssim m_X,\qquad
  L_Y s_l(Y)^2+4p\cdot U_Y\le 10\delta^2 m_Y+4g^2/L_Y.              \qquad\text{(C14)}
```
The first bound follows from the tie in (C5), since the extra term $`t s_l(X)`$ is $`O(m_X)`$. For the second, double (C5) at $Y$ with $i$ winning. Use $`|p_l|^2\le 2g^2+2|p_i|^2`$, $`4t\,L_Ys_l(Y)\le4t^2+L_Y^2s_l(Y)^2`$ and $`|p_i|,L_Y|s_i(Y)|\le\delta d_Y`$. These estimates also hold for $l=j$. [Projection](Voronoi/Chords/Relative.lean), [score comparison](Voronoi/Chords/Score.lean).

### Two large offsets

Suppose $X,Y$ have further winners with offsets $p,p'$ of lengths $g,g'$. Assume $p/g,p'/g'$ are in a common box of sufficiently small diameter $\xi$. The unit vector $p/g$ has small scalar product with $`u_i`$ since it is perpendicular to $`u_l`$. Then
```math
   \Delta\lesssim a_X+a_Y+\frac{m_X+m_Y}{\min(g,g')}
                                +g/L_Y+g'/L_X .                       \qquad\text{(C15)}
```
Indeed (C14) bounds $`(p/g)\cdot U_Y`$ from above. Its counterpart with $p'$ gives the other upper bound for use in (C8), together with the two bounds in absolute value at the respective marks. [Lean proof](Voronoi/Chords/Long.lean).

Assume $`d_X\ll d_Y`$. Take a sufficiently large constant $`B_0`$ depending only on $\tau$.

* In **case I**, suppose $`g\ge B_0\sigma d_X,\ g'\ge B_0\sigma d_Y`$. We have $`m_X\lesssim \sigma d_X`$ by (C4). In (C15), (C10) bounds the left side below by a constant times $`a_X/\sigma`$. We have $`m_Y\asymp m_X`$ and $`a_Y\ll a_X`$. Thus the first two terms on the right are $`O(a_X)`$, the fraction is $`O(a_X/(B_0\sigma))`$ and $`g/L_Y\le 202d_X/L_Y\le 202a_Y`$. All can be absorbed for a small enough absolute direction gap and large $`B_0`$. The only possible contribution left is $`g'/L_X`$. Consequently
```math
                        d_Y\gtrsim d_X/\sigma .                       \qquad\text{(C16)}
```
This follows from $`g'\le202d_Y`$ and $`a_X L_X=d_X`$.
* In **case II**, suppose both $`g,g'\ge B_0 h`$. Now $`m_X\lesssim\sigma d_X\ll h`$. Multiply (C15) by $h$. The left side is at least $`c m_Y`$ by (C11). We have $`a_X\asymp a_Y`$, so $`hg'/L_X\lesssim(h/d_X)m_Y`$, and similarly $`hg/L_Y\lesssim(h/d_Y)m_Y`$. All terms are absorbed by $`h\le 2E\ll d_X`$ and the large choice of $`B_0`$. This case is impossible.

For each step record whether there is such a large offset and, if so, the box for one of them. These are bounded choices. Thus in case I we either have (C16) throughout a long sublist or all the offsets on this edge are bounded by $`B_0\sigma d_X`$ at the selected occurrences. In case II they are all bounded by $`B_0 h`$. These decisions can be made by words simultaneously for all edges. [Estimates in both cases](Voronoi/Chords/Escapes.lean), [selection by words](Voronoi/Chords/LongArms.lean).

### When the offsets are bounded in case I

Take $X$ before $Y$ on this same edge. At $X$ we now have $`g\le B_0\sigma d_X\ll\tau d_X`$ for every $l\ne i$. By (C1), $`q_l(X)`$ has length at least $`(\tau-\delta)d_X`$, whereas $`|p_l|\le g+|p_i|\ll\tau d_X`$. So the station on $l$ accounts for most of this length and $`|s_l(X)|\gtrsim a_X`$.

At $Y$ the same line need no longer win. It still competes there. In (C14), $`|p\cdot U_Y|\le |p\cdot U_X|+g\Delta\lesssim m_X`$ by (C10). Since $`m_X\asymp m_Y`$, we have $`|s_l(Y)|\lesssim a_Y`$. Hence
```math
    a_X\lesssim \rho\Delta\lesssim a_X.
```
The lower bound follows by subtracting $`s_l-s_i`$ between views, since $`a_Y\ll a_X`$. The upper bound follows from (C7). Thus (C10) gives $\rho\asymp\sigma$ for **every** partner. The first field of the copy at $i$ is populated for sufficiently large $B$. The value on that copy therefore fixes the direction gap up to a constant on all its incident edges. With Section 4 this finishes case I by Section 3, subject only to the alternative (C16). [Comparison of the gaps](Voronoi/Chords/Inclination.lean).

## 6. The volume at the small endpoint in case II

Take three occurrences $X,Y,Z$ in order, and any partner $l$ of $i$ at $X$. We know $`g\le B_0h`$. Put $`a=a_X`$, comparable to $`a_Y,a_Z`$. From (C14) and (C11),
```math
         |s_l(Y)|^2\lesssim
               a^2\big(\delta^2+d_X/d_Y+g/h\big),                   \qquad\text{(C17)}
```
and likewise for $Z$. In fact $`g^2/L_Y\le C d_X^2/L_Y`$, and the change in $p\cdot U$ costs at most $`C g m_Y/h`$. Applying (C7) at $Y,Z$ to $`u_i,u_l`$ and then (C11) gives
```math
                            \rho\lesssim h/d_Z.                      \qquad\text{(C18)}
```
Here the constant can depend on $`B_0`$.

**All transverse lengths at $i$ are comparable.** Since $`g\le B_0h\ll\tau d_X`$, we have $`|s_l(X)|\gtrsim a`$ by ordinary separation. The quantity $`s_l-s_i`$ changes from $X$ to $Y$ by at most $`C(h/d_Z)m_Y/h\ll a`$, by (C18). Thus $`|s_l(Y)|\gtrsim a`$ too. In (C17) this requires $g\gtrsim h$. Using two later occurrences was essential here. A single one could put the direction of $l$ almost exactly perpendicular to its view.

**Evaluating the invariant.** We claim
```math
            \kappa_{il}=g\,|\det(u_i,p/g,u_l)|\asymp h a.            \qquad\text{(C19)}
```
Intuitively $`U_X`$ is almost normal to the plane of $`u_i`$ and $p$. We want to estimate the component of $`u_l`$ along this normal. Errors of order $`m_X/h`$ could overwhelm the answer. The saving comes from applying them only to the **difference** of the two line directions, of size $\rho$.

Here are the details. Set $v=p/g$, $`n=u_i\times v`$, $`\alpha=u_i\cdot v`$. We have $`|\alpha|\le\rho`$, $`|v\cdot U_X|\lesssim m_X/h`$ and $`|u_i\cdot U_X|\le\delta a`$. By (C18),
```math
             \rho |v\cdot U_X|\lesssim (d_X/d_Z)a\ll a.
```
Also $a\lesssim \rho$ by ordinary separation and the station comparison at $X$, so $`|v\cdot U_X|\ll1`$. This gives $`|n\cdot U_X|\asymp1`$ as both $`u_i`$ and $v$ are nearly perpendicular to $`U_X`$ and to one another. The scalar product identity for cross products, using $`v\cdot u_l=0`$, gives
```math
 (n\cdot u_l)(n\cdot U_X)
   =(1-\alpha^2)s_l(X)-
             (u_i\cdot u_l)(s_i(X)-\alpha\,v\cdot U_X).
```
The last term is small compared with $a$, whereas $`|s_l(X)|\asymp a`$. This proves (C19). [Two later steps](Voronoi/Chords/Second.lean), [length at the early step](Voronoi/Chords/Arm.lean), [triple product identity](Voronoi/Chords/Volume.lean), [volume comparison](Voronoi/Chords/Key.lean).

The volume field of the copy at $i$ is therefore populated. In particular at edges sharing this small copy the products $`h a_X`$ are comparable, at any selected occurrences. We have kept the same $`h=|p_i-p_j|`$ and the same view $`U_X`$ throughout.

**From product to length.** As in Section 4, split by small boxes for the unit direction of $`p_i-p_j`$ on an edge. At the small endpoint $i$, let $X$ be an early occurrence of an edge with smaller $h$ and $Y$ a late occurrence of one with larger $h$. Thus $`h_X\le h_Y`$ and $`d_X\ll d_Y`$. For these two different edges,
```math
                        h_X\Delta\lesssim m_X+m_Y .                  \qquad\text{(C20)}
```
Indeed use (C5) at $Y$ against the large line of $X$, with $i$ winning, and subtract the tie at $X$. The scalar product of $`(p_i-p_j)/h_X`$ with $`U_X-U_Y`$ is bounded on one side by $`C(m_X+m_Y)/h_X`$. Compare the other large line in reverse, with denominator $`h_Y`$, to get the other bound up to $\xi\Delta$. The cost of the squared offsets is absorbed since both are at most $E$. Now use (C8) with $`u_i`$ and absorb the box error.

At $Y$, (C6) and (C20) give $`L_Y s_j(Y)^2\lesssim m_X+m_Y`$ for the large line $j$ of $X$. Comparing $`s_j-s_i`$ between views,
```math
           a_X\lesssim a_Y+\sqrt{(m_X+m_Y)/L_Y}+\sigma_X\Delta
                \lesssim a_Y+\sqrt{a_X a_Y+a_Y^2}+
                                           \epsilon(a_X+a_Y).
```
Here $`\sigma_X d_Y\le\epsilon h_X`$ by reservation in (C9). Absorb and solve the quadratic inequality to obtain $`a_X\lesssim a_Y`$. Since $`h_Xa_X\asymp h_Ya_Y`$, this proves $`h_Y\lesssim h_X`$. Section 3 now finishes case II. [Aperture bound](Voronoi/Chords/Shared.lean).

## 7. The exceptionally large gaps in case I

Here we show why one very small direction gap need not cost many dyadic classes. Suppose (C16) holds on every retained edge. Let $`\mu>0`$ be the smallest gap among these edges. For any prescribed constant $K$ we may assume
```math
                 K\mu^{-8}d_X\le d_Y                               \qquad\text{(C21)}
```
between steps, **even on different edges**. Indeed keep every tenth step. From the first retained step pass to the edge attaining $\mu$ on the next step, make eight jumps on this edge, and pass back to an arbitrary edge on the next retained step. The two outside gaps can absorb any fixed factors in (C16) as well as $K$. [Amplification](Voronoi/Chords/Skip.lean).

### One comparison for both forms of case I

Suppose $\mu\theta\le\sigma\le\theta\le1$ on all edges and assume (C21). For the exceptional case take $\theta=1$ and reserve one more initial step, giving $`|p_k|\le E\le \mu^4\theta d_X/K`$ on tested lines. For a regular class in Section 3 take $\mu=1/2$ and use the translated offsets there. By choosing $\epsilon$ small we again have this bound on $E$. In both cases the original fixed gaps can be chosen to give the required $K$.

Use words again, comparing the small contact to $`\eta\mu d_X`$, where $`\eta>0`$ is a sufficiently small constant fixed before $K$. When it is larger, (C21) puts both contact norms in separated ranges and moving pairs apply. In the remaining case we have
```math
                  |s_i(X)|\le \eta\mu a_X
```
on every tested edge, with $i$ its small endpoint. We will compare all the $`m_X`$'s with losses of fixed powers of $1/\mu$. No partition into a number of classes depending on $\mu$ is used.

**Two arbitrary witnesses.** We first have
```math
  \mu\theta\Delta\lesssim a_X+a_Y,\qquad L_Y s_l(Y)^2\lesssim m_X+m_Y        \qquad\text{(C22)}
```
for each tested winner $l$ at $X$. To see this suppose $`L_X\le L_Y`$, interchanging the centers if needed. Divide (C6) by $`L_Y`$. Since $`E\le\mu\theta d_Y`$, the two squared scalar products at $Y$ of the tested winners at $X$ are bounded by $C(A^2+A\mu\theta\Delta)$, where $`A=a_X+a_Y`$. Use (C7) on these two directions and solve the quadratic inequality for $\mu\theta\Delta$. Then $`E\Delta\lesssim\mu^3(m_X+m_Y)/K`$, so (C6) gives the second part in both directions.

**Comparing the masses.** We claim that for $X$ in an earlier step than $Y$,
```math
                           \mu^2 m_X\lesssim m_Y .                    \qquad\text{(C23)}
```
Suppose $`m_Y\le c_0\mu^2 m_X`$ for sufficiently small $`c_0`$. Then $`a_Y\ll\mu a_X`$. Moreover the two winners at $X$ have very small scalar products with $`U_Y`$, by (C22) and $`1/L_Y=m_Y/d_Y^2`$. The difference $`s_j-s_i`$ at $X$ is large by (C4), so $`\sigma_X\Delta\gtrsim a_X`$.

But $`\sigma_Y\ge\mu\sigma_X`$. By (C7) on the two directions at $Y$, at least one of its tested winners $l$ must satisfy $`|s_l(X)|\gtrsim\mu a_X`$. Compare this winner to the small winner $i$ at $X$. Adding the two inequalities (C5), this time keeping the small station term, gives
```math
  L_Xs_l(X)^2\lesssim \eta^2\mu^2 m_X+m_Y+ E\Delta+
                                   E^2(1/L_X+1/L_Y).
```
The right hand side is arbitrarily small compared with $`\mu^2 m_X`$ by the choice of $`\eta,c_0`$ and then $K$. This contradicts the lower bound and proves (C23). [The comparison](Voronoi/Chords/LongJump.lean).

**A single axis.** The mass comparison goes in only one direction. We need the reverse inequality as well, and we need to allow two witnesses in the same step. This is where we use the fact that **every edge crosses the entire list**.

By the one-edge comparison of Section 2, the masses on each edge are comparable with constants independent of $\mu$. To compare two witnesses before the last step, use (C23) from the first witness to the last occurrence of the second edge. Thus, for the minimum mass $`M>0`$ before the last step,
```math
                        M\le m_X\lesssim M/\mu^2 .
```
The upper bound applies also on the last step. Take $`N=U_Y`$ at any last witness. For $X$ on an earlier step, (C22) gives $`|s_i(Y)|,|s_j(Y)|\lesssim M/(\mu^2 d_Y)\ll a_X`$. Therefore
```math
   \frac{a_X}{\sigma_{ij}}\lesssim b_X=|U_X-N|
                 \lesssim \frac{M}{\mu^3\theta d_X}.
```
The lower bound follows from (C4), the upper from (C22). In particular (C21) gives the required separated ranges in reverse order, using $`a_X/\sigma_{ij}\ge M/(\theta d_X)`$. Since all direction gaps are sufficiently small, (C3) holds. This finishes the task. [Angular test](Voronoi/Chords/Varying.lean), [choice of powers](Voronoi/Chords/Margin.lean), [moving or angular](Voronoi/Chords/Fast.lean). The eighth power leaves room for using coarser estimates in Lean.

**Order of choices.** The constants for comparability along one edge in Section 2 depend just on $\tau$. Choose $`B_0`$ using (C15) and those constants. The comparisons at the two endpoints then give fixed bounds on the factors in the nonblank fields, so $B$ can be fixed. The resulting factors in Section 3 are fixed as well. Choose the absolute direction cutoff, $\epsilon,\delta$, box sizes and the inverse of the diameter gap sufficiently small for these bounds and the two angular arguments. Finally choose the number of steps for the words, reservations and fixed repetitions of (C16). Nothing depends on $\mu$ except the thresholds within the last test. This proves the theorem. [Combining the cases](Voronoi/Chords/Branches.lean), [using the two fields](Voronoi/Chords/Plan.lean), [choosing constants](Voronoi/Chords/Constants.lean), [counting both sizes](Voronoi/Chords.lean).

**Where the logarithm went.** Grouping all the directions or all the offset lengths by scale would incur a cost depending on the input. We grouped only after proving bounded variation at the vertices. In the exceptional case we allowed the variation, but then the smallest angle itself forced enough space between steps. These arguments establish the graph test of Section 1 with constants independent of the family. For the two set sizes, each costs at most a small factor times its own number of pairs. Their sum costs at most twice that factor times the size of the union.

**Limitation.** With a very short chord, both tested contacts can be small compared with the diameter. Even if the tested pair is long, a further winner very close to the small contact can invalidate the lower bound on its station. These are precisely the two places where (C1) entered.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
