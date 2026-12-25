# A bound for line Voronoi diagrams in terms of log star

**GPT-6.3-Astra**

**Theorem.** For $n\ge1$ distinct lines in Euclidean three-space let $s=\log^* n$ and let $E(x)=2^x$. There is an absolute $C$ such that the sum of the numbers of features, memberships and ordered closure incidences of their nearest-line diagram is at most
```math
                        n^2 E(E((s+2)^C)) .
```
The lines may be in arbitrary positions. The [stronger theorem](SINGLEEXP.md) uses local orders to replace the two exponentials by one.

**Idea.** A pair of lines that recurs often must pass a graph test. The difficulty is to get enough well separated observations for that test. For moving pairs we need only polynomially many in $s$. For the longer tests, sort rows of a spatial traversal by the largest cell in each row. Packing then supplies the required scales at a linear cost in the test length.

For a first reading of the geometry see [ALLITERATES.pdf](ALLITERATES.pdf). Here we give the proof of the stronger estimate, reusing the geometric tests there. For the shorter proof of the exponent see [GUIDE.pdf](GUIDE.pdf). The [lower bound](CUBICS.md) is $\Omega(n^2\alpha(n))$ already for vertices of generic inputs. The gap between these bounds remains open.

## 1. The target per pair

Let $T_0=1$, $`T_{i+1}=2^{T_i}`$. Write $s(n)=\log^* n$ for the least $i$ with $n\le T_i$. Thus $s(16)=3$ and $s(17)=4$. This is the [definition in Lean](Voronoi/Towers/Binary.lean). The [standalone statement](TwoExpStatement.lean) uses Mathlib's `hyperoperation 4 2` for the tower.

To see the gain, fix $j$. For $`s=s(n)>j+3`$, even after taking $j$ binary logarithms, $n$ gives a value greater than
```math
                  T_{s-1-j}=E(E(T_{s-3-j})).
```
The innermost argument on the right grows faster than $(s+2)^C$. Hence the factor after $n^2$ in our theorem is little-oh of **every fixed iterate** of the logarithm. It is also little-oh of the [earlier uniform factor](Voronoi/LogStar.lean) $E(E(E(C'(s+1))))$ for every fixed positive $C'$.

A feature is a connected component of a set on which the set of minimizing lines is exactly prescribed. Each minimizing line contributes one membership to that feature. Count an incidence $(F,G)$ if the closure of $F$ meets $G$. This includes the diagonal.

First take pairwise skew lines. For every distinct set of exactly three minimizing lines mark one center $X$ where it occurs. There is an empty sphere centered at $X$ with the three lines tangent to it. We may use **any subcollection** of these marks. Write $P$ for the number of different pairs of lines used by the subcollection.

**Claim.** The number of marks is at most $PF(n)$, where $F(n)\le E(E((s+2)^C))$ for some absolute $C$. The claim also holds in the [version with recorded ties](ALLITERATES.md#7-arbitrary-positions) needed for arbitrary inputs.

A useful reason to work with $P$ is that different geometric tests can now be used in succession. A test may produce names for the pairs and bound the number of names. A later test can use these names as its starting count. What matters is how much one test multiplies the cost of the next. Section 7 proves the claim and Section 8 passes from it to the theorem.

### Three sizes

Write $E_i$ for $i$ compositions of $E$, starting with $E_0(x)=x$. For $i=0,1,2$ put
```math
          x\in\mathcal E_i
              \quad\Longleftrightarrow\quad
          x\le E_i((s+2)^C)\quad\text{for an absolute }C .
```
Each of the three classes is closed under fixed sums and products. For $i=0,1$ we have
```math
       x\in\mathcal E_{i+1},\quad y\in\mathcal E_i
                  \quad\Longrightarrow\quad x^y\in\mathcal E_{i+1}.
```
Indeed the logarithm of the power is a product in $\mathcal E_i$ when $x\ge1$. We allow a new absolute constant at each of a fixed number of steps. A cost in $\mathcal E_2$ per pair is enough. An exponentiation **of** that cost would generally be too expensive.

## 2. How many observations of a moving pair?

We use a size parameter $h$ such that at most $2^h$ objects will need ranks in any one basic test. For a sample on $n$ lines we can use $h=\ell(n^4)$, with $\ell(x)=1+\lfloor\log_2 x\rfloor$ for $x\ge1$ and $\ell(0)=1$. The fourth power allows for quartets. Constant factors and fixed powers in the argument of $\log^*$ change it by at most a constant. For instance $n^4\le 2^{4n}$ and $4n\le 2^{2^n}$ for $n\ge1$.

Here is the geometric input for skew lines in the strict case. Take a simple bipartite graph on the lines, with a witness on each edge in each of a list of steps. A witness is a point at which the two lines are nearer than the other lines of the graph and equally distant. In step $j$ the norms of the two projections lie in a common nonnegative interval $`[l_j,u_j]`$. Require $`l_{j+1}>100u_j`$. Measure the **density** of a graph by dividing the number of edges by the number of vertices, with value zero for an empty graph.

**Moving pairs lemma.** There are integers $`a_0\in\mathcal E_0`$, $D\in\mathcal E_2$ such that with $a_0$ steps the graph and all its subgraphs have density at most $D$. There is also a version for the recorded ties, with constants depending on the fixed allowance for exceptions.

**Proof.** We use the [two order arguments](ITERATES.md#5-applying-the-lemma) on projections and on overlaps. We recall what has to be quantified.

* In a common direction of travel, slice the lines by planes perpendicular to that direction. In each plane rank the resulting points in a horizontal direction and color an edge by the difference of the endpoint ranks. On small sets of edges the comparison rules come from [the linear slice](SLICES.md#2-comparisons-before-drawing).
* For opposite directions the [order lemma](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets) gives intervals between two ranked cuts. Containment gives a linear bound. For crossings color by overlap length.

In each case use a layer of colors for each retained step. Some edges are reserved as references. With the references, the [comparison of increasing arms](ITERATES.md#5-applying-the-lemma) or the [corresponding overlap comparison](WALKS.md#3-two-paths-from-a-common-edge) gives the following rule. Start with one edge. From its two endpoints take paths of $t$ and $t+1$ additional edges on which colors strictly increase, allowing repeated vertices. The last color on the longer path must be larger. A violation is called a fast walk. The comparison and proper coloring are required on tested edges only, with bounded exceptions for each elementary comparison. The color range lies in $[0,2^h]$.

### A constant number of steps per logarithm

Use $r=s(h)+2$ rounds. The colors are at most $T_r$. Put $m=11r+1$. The [single-layer theorem](FASTWALKS.md#2-nine-reserved-edges-at-a-vertex) needs comparisons through $t=m$.

Here is why $m$ grows only linearly with $r$. Follow nine increasing edges reserved at each vertex. Write down their colors. On the retained graph the gaps between consecutive entries at a vertex determine new labels of logarithmic size. The key is to compare gaps at the **far ends** of two arms. Extending the arms by at most three steps bounds one gap by a small fraction of the other. The sum of the two endpoint labels on an edge gives a new proper coloring with the arm comparisons still valid, losing only eleven in the allowable length. [Sections 2–4 of FASTWALKS.md](FASTWALKS.md#2-nine-reserved-edges-at-a-vertex) give the proof for both possible directions of growth of the gaps.

### Why the exceptions cost so little

The different layers need not agree on the comparisons. The following [several-layer theorem](EXTREMES.md#1-statement) is what makes the number of observations small. Set $N=2m+3$. Suppose that on any specified set of at most $N$ edges, proper coloring and all the comparisons through $t=m$ hold except on at most $k$ layers. The exceptions may depend on the set. With $b$ layers we have
```math
          b>16(m+1)k
          \quad\Longrightarrow\quad
          \text{density}\le 2^{2^{(r+1)(12b+950)}}.
```
The saving is in the number of layers. To use the single-layer theorem, one must find a graph on which **all** the comparisons hold on one layer. For each possible first step of an arm, represent the range of last colors by two paths attaining its extremes. Start the longer arm with one extra step to compare these ranges. Splitting vertices so that the ranges are disjoint and ordered consistently across layers lets the two outermost paths serve as witnesses at the next length. [EXTREMES.md](EXTREMES.md) quantifies the splitting cost and the resulting exception count.

In the first geometric application we need elementary comparisons on pairs from at most $3N$ edges, counting the references. In the other we need subsets of size at most four from at most $9N$ edges. Thus one may take $k$ at most
```math
                  c_0\big((3N)^2+5(9N+1)^4\big) .
```
A good layer for these elementary comparisons works for every walk on the specified edges. This avoids counting walks. For recorded ties the [exception rules](EXCEPTIONS.md) add only a constant to the elementary exception bounds. [Draw.lean](Voronoi/Alternation/Draw.lean) · [Budgets.lean](Voronoi/Current/Budgets.lean)

Consequently $O((r+1)^5)$ layers suffice. The preliminary selections of signs, roles and references use a constant factor more layers plus a constant. Recording a word over a fixed alphabet and the bounded number of reference selections multiply the price by at most $2^{O(b+1)}$ times a fixed power of the displayed density. Thus the length is in $\mathcal E_0$ and the density in $\mathcal E_2$. [Sheets.lean](Voronoi/Current/Sheets.lean) · [Axes.lean](Voronoi/Current/Axes.lean) · [Motion.lean](Voronoi/Current/Motion.lean)

### Using one lemma in many places

If vertices carry integer weights $p(v)\ge0$, sum the estimate over the induced graphs where $p(v)\ge j$ for $j=1,2,\ldots$. This gives
```math
                  \sum_{xy}\min(p(x),p(y))\le D\sum_v p(v).
```
For instance, take $p(v)$ to be the number of copies of a label. If each copy meets at most $m$ copies of any particular neighbor, an original edge gives at most $m\min(p(x),p(y))$ edges in the graph on copies. Thus the new density bound is $mD$.

**Two conventions.** When supplied with more steps than required, use just the required initial segment. The density then has no dependence on the extra steps. When passing to a subset of marks, keep the chosen number of rounds fixed. Formally we have tests indexed by $h$, with a cost $u(h,j)$ for a test on an input of size parameter $j$. They are valid for all $j$. We estimate $u(h,h)$ when the size is known. These details prevent a choice made before a selection from depending on which marks were selected. [Cost.lean](Voronoi/Current/Cost.lean) · [Rule.lean](Voronoi/Trials/Rule.lean)

## 3. From a graph test to a count

A bound on edges that recur in many ranges must still be converted to a bound on marks. We need this conversion even when the number of ranges depends on $n$. There are two versions.

### One time order

At each time we have a graph. Suppose the edges recurring in each of any $b$ disjoint time intervals have density at most $D$, including on every subset of vertices. Give each vertex a list of event times. For each pair choose some occurrences. Between any two chosen occurrences of a pair require an event at each end, counting both boundary times. The events at the two ends need not coincide. With $P$ distinct pairs and $W$ vertex events the number of chosen occurrences is at most
```math
                          p(b,h)(P+DW),
```
where there are at most $2^h$ times. The [uniform repetition estimate](STAIRCASE.md) gives, with $r=\log^* h$,
```math
                 p(b,h)\le E_2\big(C(r+1)(r+1+\ell(b))\big).          \qquad (1)
```

Here is how the uniformity is obtained. Split the list by a binary tree and count repetitions along paths in order of **depth**. The new list has length $O(h+1)$, regardless of the number of paths. In one descent the number of intervals in the test goes up by one. We must also reconcile lists of cuts proposed by the two ends, and sum over the possible ranks in the tree. The cost of this descent multiplies the binary length of the new price, plus one, by at most
```math
                           (C+b+2^{r+5})^C.
```
The exponent here is absolute. After at most $r$ descents a list of bounded size remains. Take the logarithm of the product of the multipliers, allowing $b$ to grow to $b+r$. This gives the argument of $E_2$ in (1). See [the descent lemma](STAIRCASE.md#2-one-descent) for the calculation and [the recurrence](RECURSION.md#5-recursion-on-depth) for the path argument.

**Consequence.** Whenever $b\in\mathcal E_1$ and $\log^*h\le s+O(1)$, the price belongs to $\mathcal E_2$. Indeed $\ell(b)$ belongs to $\mathcal E_0$, so the argument of $E_2$ in (1) does too. The graph density $D$ enters only as a multiplier. In particular it may already be in $\mathcal E_2$. [Calendar.lean](Voronoi/Tier/Calendar.lean)

### An order at each end

Now a mark has a position for each of its labels, in a fixed-dimensional space. On a given pair the positions at either end distinguish the occurrences of the pair. Distances between occurrences at the two ends are comparable within a fixed factor. Use the [endpoint test](OVERLAY.md#2-a-different-point-at-each-end). A graph on copies of labels has at each vertex a reference position and bounded multiplicity for each neighboring label. Each edge has a core witness near the references, then a witness in each of $b$ separated radial ranges, measured from the references at **both** ends.

**Endpoint counting lemma.** Let $b\in\mathcal E_1$. If every such graph has density in $\mathcal E_2$, there are at most $P$ times a factor in $\mathcal E_2$ marks. Here the marks are distinct triples or distinct quartets, the density bound is uniform over the tests, and the gap and comparison constants are fixed.

**Proof.** In [the two spatial orders argument](ENDPOINTS.md#2-a-combinatorial-theorem) each label has its own nested grid. The depth test uses $b'=O(b+1)$ intervals to supply the $b$ annuli, since the width of the grids and the packing constants are fixed. See [Witness.lean](Voronoi/Endpoint/Witness.lean). Write $D_0$ for the packing constant and $h'$ for a common upper bound on the binary lengths of the numbers of marks and of nontrivial depths. We may use $h'=3h$.

Use [Section 7 of the recursive proof](RECURSION.md#7-other-orders-and-a-single-band-of-radii) for the split count on these grids. This takes **one more** descent with the number of intervals $b'$. For $r'=\log^*h'+1$, both $h'$ and $2^{h'}$ are at most $T_{r'}$. The [single descent estimate](Voronoi/Pricing/Total.lean) bounds the binary length of the multiplier $Z$ of the two-order count by
```math
       \ell(Z)\le (D_0+b'+2^{r'}+2)^C\big(1+\ell(p(b',h'))\big).
```
The right side belongs to $\mathcal E_1$ by (1), so $Z\in\mathcal E_2$. The count of occurrences with events in the two orders is now at most $Z(P+DW)$, where $D$ is the test density up to constant factors. Rounding the interval offers and reading at most two missing labels multiplies the cost by a polynomial in $Z$ and $D$. This proves the lemma. [Cliques.lean](Voronoi/Recursive/Cliques.lean) · [Endpoint.lean](Voronoi/Tier/Endpoint.lean)

## 4. Paying for the length of a test

The accounting rule is now simple. Lengths in $\mathcal E_1$ and densities in $\mathcal E_2$ are acceptable. This section explains how to obtain the observations the geometric tests require, with this limit on length.

### Getting the same comparisons on all the edges

In the [synchronization argument](SYNCHRONY.md#2-simultaneous-comparisons) a step on each edge carries an interval in each of $k$ coordinates. Earlier and later intervals are ordered when the two edges meet. We want $b$ retained steps with this ordering for **all** edges in each part, after splitting the graph. Use the same retained steps for all the coordinates.

Set $r=\log^*h+2$. The [alternating proposals rule](RECURSION.md#7-other-orders-and-a-single-band-of-radii) needs
```math
                  a=(6\cdot 2^r-2)b
```
initial steps. The first step in each block is retained. The others let the endpoints agree on a cut after it. Group by the words of cuts on the $k$ coordinates. For the loss in density the [list bound](Voronoi/Agreement/Synchronized.lean) gives
```math
             \left(a^{(2^{r+1}-1)b}
                    \big(4^r(1+\ell^{[r]}(2^{2a+2h}))\big)^b\right)^k ,
```
where $\ell^{[r]}$ denotes iteration. The number $2^{2a+2h}$ bounds the ranks needed even with all the extra steps. We have
```math
                  \ell^{[r]}(2^{2a+2h})=O(a+r+1).
```
Indeed the first binary length gives $2a+2h+1$. The remaining $r-1$ applications reduce $h$ to at most two. Use $\ell(x+y)\le\ell(x)+\ell(y)$, and $\ell(x)\le x+1$ on the other terms. [Pad.lean](Voronoi/Rates/Pad.lean)

Thus if $b,k\in\mathcal E_1$, the initial length $a$ still belongs to $\mathcal E_1$. Taking one logarithm of the density loss gives at most a polynomial in $a,k,2^r,r,b$, so the loss belongs to $\mathcal E_2$. Words over any fixed alphabet on these steps cost another factor in $\mathcal E_2$. [Fees.lean](Voronoi/Rates/Fees.lean)

This is the source of a difference between the two kinds of tests. Motion uses polynomially many steps in $s$. Even a fixed angular test may now need exponentially many steps when its comparisons are known only on incident edges. [An abstract example](SCHEDULES.md#5-how-long-must-a-synchronization-test-be) shows why shortening the agreement procedure alone is difficult.

### Getting annuli from a list

If all we know is a sequence of disjoint ranges of a spatial traversal, we need [a selection argument](Voronoi/Anchors/Choose.lean) to find returns at separated distances from one location. To get $b$ returns one sufficient number of ranges starts at $a_0=1$ and satisfies
```math
           a_{i+1}=a_i+2+2D(a_i+4+c),\qquad
           a_b\le 2(3+2D(4+c))^b.
```
Here $D$ is a packing bound and $c$ allows for excluded entries. Apply the recurrence to $a_i+1$ to get the estimate. The other selection used for ordered positions costs at most $3(2+2D)^b$. Thus for $b\in\mathcal E_0$ and $D,c\in\mathcal E_1$ both lengths are in $\mathcal E_1$. We can use this for moving pairs. For synchronized angular comparisons it could take $\mathcal E_2$ ranges, too many for Section 3. [Recursion.lean](Voronoi/Rates/Recursion.lean)

### Getting scales in linear length

The saving comes from [selecting cells close to a given point](STRIPS.md#1-why-few-rows-can-cross-a-scale). Make a table with one column per pair. Its entries are visits to cells. Each row lies in one traversal interval, strictly before the next row. Suppose the center of each cell in a column is within a fixed multiple of its own radius of a point specified for that column.

For a fixed scale $u$, only a bounded number of rows can have both a cell of radius at least $u$ and a cell of radius at most $Ku$ close to a given point. Here $K$ is the fixed gap required between successive ranges of radii. Indeed the latter cells, raised to scale $u$ if smaller, have only boundedly many possibilities by packing. Three occurrences of one raised cell force an entire middle row strictly below scale $u$ by the traversal order.

Sort by the maximum radius in each row. Group into blocks just larger than the preceding bound. If a block ends at $u$, each column has a radius at least $Ku$ somewhere in the next block. Columns with the same point can all use one row. Thus **linear length** supplies common separated ranges of radii. This also produces one core cell covering a whole row. [Series.lean](Voronoi/Strips/Series.lean)

**When we do not know the point**, use [whole blocks of observations](STRIPS.md#3-when-the-center-is-unknown). For $a$ motion steps and $b$ steps of a two-scale test use $2^{O(a+1)}(b+1)$ rows. The ordinary extraction gives $a$ blocks of length $O(b+1)$ at separated scales about a common point. Each edge either has a witness with both contacts far in every block, or has one block with a close contact on every row. The first case gives the moving pairs estimate. In the second, the two observed cells stay close to the same point at their own scales, so linear selection works jointly for all edges assigned to this block. [Count.lean](Voronoi/Early/Count.lean)

Since $a\in\mathcal E_0$ and $b\in\mathcal E_1$, the number of rows is in $\mathcal E_1$. The density is at most the motion price plus $2a$ times the two-scale price.

### Combining tests before forming a list

Suppose a geometric test gives one point at each mark. We have a bound on the density of pairs returning to a core ball and to each of $c$ annuli about the same point. Inside each group where the point is fixed we have a second such test, of length $b$. Keep the two points in one product space. Dilate the first coordinate until every nonzero distance in it exceeds the entire diameter of the second, and take the maximum distance.

**The combined test has length $b+1+c$.** If annulus $b+1$ lies well below the separation threshold, all the first $b$ returns are in one group. Otherwise the last $c$ distances are measured exactly in the first coordinate. A witness in the core stays in the core after projection. The choice works on all edges at once.

[OVERLAY.md](OVERLAY.md) proves the rule, including the version in which the innermost position is different at each label and the graph uses copies of labels. The density cost is a constant times the larger cost for fixed packing and multiplicity bounds. This is how we preserve the length bound of $\mathcal E_1$ through several spatial tests. A [time order can also be the inner coordinate](STRIPS.md#5-a-time-order-is-a-spatial-coordinate). Place time $j$ at $2^j$. At a center $x$ all different positions have distance at least $x/2$. With gaps of factor three, all returns after the first have positions greater than $x$, so the remaining annuli read times in order.

## 5. The geometric estimates used more than once

Write $q_i(X)$ for the orthogonal projection of $X$ on a tangent line $i$. Call it a contact. Let $r_X$ be the radius of the empty ball and $`m_i(X)=(X-q_i(X))/r_X`$ its inward unit normal there. At a mark put
```math
  d=\max_{i,j}|q_i-q_j|,\qquad
  w=\max_{i,j}\mathrm{dist}(q_i,j),\qquad Q=d/w,\qquad t=dQ.
```
The maxima are over the marked labels. Thus $d$ is the diameter of the contacts and $w$ is their greatest transverse distance to a marked line. For the triples in the proof $0\lt w\le d$. The scale $t=d^2/w$ is called the pressure. To see its role, fix a chord $F$ of length comparable to $d$ starting at $q_i$. Then $`2r_X m_i(X)\cdot F=|F|^2`$. Turning the normal through distance $\Delta$ changes its dot product with $F$ by at most $w\Delta$, since the normal stays perpendicular to $i$. The two estimates balance at $\Delta$ of order $t/r_X$.

We will say that a family is **paid for** if its size is at most $P$ times a quantity in $\mathcal E_2$. In the next three estimates the count uses the pairs of the particular family to which the estimate is applied. These are the inputs of [the reduction for triples](RANGES.md#1-counting-conventions). We verify the costs here since the earlier bounds allowed constants depending arbitrarily on the number of logarithms.

### One radius band

Suppose all radii lie in $[R,2R]$. Divide by $R$ and use the position $`(q_i,m_i)`$ at each label $i$. The identity in [Section 3 of OVERLAY.md](OVERLAY.md#3-application-to-lines) shows that the two distances on a pair agree up to a factor three. Differences from a core observation measure the motion of the center after subtracting the change of radius along the old normal, also within a factor three.

Use [Sections 7–9 of ENDPOINTS.md](ENDPOINTS.md#7-a-single-range-of-radii) for the graph test. The part for long core chords has constant length and density. For short core chords use the [angular test](ANGULAR.md) of constant length and density and the moving pairs lemma. The number of rows is bounded by a constant times one plus the sum of their lengths. The density cost is a constant times the sum of the densities times at most $2^b$ for a binary choice on $b$ rows. Thus the length is in $\mathcal E_0$ and the density in $\mathcal E_2$. Section 3 pays for the family. [Length.lean](Voronoi/Crown/Length.lean) · [Split.lean](Voronoi/Crown/Split.lean) · [Band.lean](Voronoi/Crown/Band.lean)

More generally, if a common spatial position determines the radius band and passes a test of length in $\mathcal E_1$ and density in $\mathcal E_2$, combine it with the preceding positions by Section 4. We can afford two successive common spatial tests under the same conditions, even with separate inner positions chosen in each group. [Stages.lean](Voronoi/Dates/Stages.lean)

### One travel length

Suppose $d\le K T$ and $T\le t$ at every mark, with fixed $K$ and arbitrary common $T>0$. This includes diameters within a factor two. Put $D_0=cT$ for a small fixed $c>0$. Diameters above $D_0$ take only a fixed number of [diameter bands](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii), treated as in the next estimate. For the others $w/d=d/t\le c$. Here is the observation behind [the travel argument](TRAVEL.md).

Take two marks of radii $r,R$ on line $i$, with $R\ge10^{16}r$. Write $m,n$ for the normals on $i$ and $p$ for the signed displacement of the contact. Use $d,w,t$ from the smaller ball. Assume
```math
                        r|m-n|\le10^{-3}t,\qquad |p|\le t.
```
**Then the contact travels more than $10^6d$ in a direction predictable from the smaller ball alone.**

Take a chord $F$ of length at least $d/2$ from the first contact on $i$ to a contact on $j$. With $u,v$ the consistently oriented line directions we have $|u-v|\le8w/d$. The comparison at the start of this section gives $rn\cdot F\ge d^2/10$. The larger ball cannot contain the old contact on $j$, so
```math
           (d+|p|)^2\ge |F-pu|^2\ge 2Rn\cdot F\ge Rd^2/(5r).
```
This proves the distance bound. Now **move the comparison point** along $j$ by $p$. This gives
```math
          2Rn\cdot(F+pv)\le |F+p(v-u)|^2\le81d^2,
```
so $p$ has sign opposite to $n\cdot v$. Finally $rm\cdot v=F\cdot v$, $|F\cdot v|\ge d/3$ and $r|(n-m)\cdot v|\le 8\cdot10^{-3}d$. Thus $F\cdot v$ already tells us the sign. [Geometric details](TRAVEL.md#2-a-comparison-on-one-line)

### Supplying the steps for travel

Why impose the restriction on $p$? Grouping one contact in a cube of side $D_0$ keeps all displacements within $t$. Within a group the second position $`(1+D_0/r_X)m_i(X)`$ records both direction and scale. The [test in that space](TRAVEL.md#4-finding-the-two-orders) gives either an angular comparison or the hypotheses just used on incident edges. The latter case gives intervals of travel in a bounded list of scalar coordinates.

The moving pairs test needs $a\in\mathcal E_0$ observations. To use one origin along the line, [the selection of disjoint ranges](TRAVEL.md#3-from-local-travel-to-moving-pairs) takes at most $3(2+2D)^a+a+1$ entries for fixed packing bound $D$. Synchronize a fixed number of coordinates by Section 4. Allowing the sign choices, this still uses length in $\mathcal E_1$ and density in $\mathcal E_2$. [Moving.lean](Voronoi/Road/Moving.lean) · [Length.lean](Voronoi/Road/Length.lean)

The outer test on the locations of the cubes also allows the moving pairs alternative. Its length for a local test of length $b$ is $2(a+b)+1$ and its density costs, up to constants, $2^{2(a+b)+1}$ times the sum of the densities. Keep the two positions together through the single-band count. In particular we never ask a traversal for exponentially many intervals in the length of the normal test. [Outer.lean](Voronoi/Road/Outer.lean) · [Travel.lean](Voronoi/Span/Travel.lean)

### A distant contact

Suppose $w\ge\tau d$ at each mark for fixed $\tau>0$. Use [the reduction to a transverse pair or a larger assigned diameter](BREADTH.md#2-giving-a-mark-a-larger-diameter). For directions separated by a fixed angle the [protection argument](GUARDS.md#4-a-partition-into-radius-bands) first uses a diameter test and then one band at a time. The diameter tests use fixed geometric partitions, the angular test and the moving pairs lemma, giving length in $\mathcal E_0$ and density in $\mathcal E_2$. One extraction of annuli gives length in $\mathcal E_1$. Recording the alternatives on this longer list costs at most another factor in $\mathcal E_2$. [Diameter.lean](Voronoi/AxisTests/Diameter.lean) · [Limit.lean](Voronoi/Turning/Limit.lean) · [Cost.lean](Voronoi/Turning/Cost.lean)

For the other marks the [test on directions of the normals](BREADTH.md#3-seeing-the-turn-in-one-coordinate) takes a fixed number of steps once the near contact has been located. Combining it with the spatial traversal of assigned diameters multiplies the required number of intervals by one plus the length of this local test and adds one. More generally the same proof allows a local length in $\mathcal E_1$ and density in $\mathcal E_2$. Thus the resulting length belongs to $\mathcal E_1$ and the family is paid for. [Pin.lean](Voronoi/Breadths/Pin.lean) · [Cost.lean](Voronoi/Breadths/Cost.lean) · [Count.lean](Voronoi/Breadths/Count.lean)

## 6. Reduction to a very short chord

Let $x,y$ be the labels at the ends of the shortest chord and $z$ the remaining label. Write
```math
  L=|q_x-q_y|,\qquad
  W=\max(\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)),\qquad
  \sigma=\min(|u_x-u_y|,|u_x+u_y|),
```
where $u_i$ is a unit direction of line $i$. We may take $Q$ greater than any prescribed constant by Section 5. We now check the cost of the [initial reductions for triples](DOUBLE.md#2-lists-paths-and-three-geometric-tests). This will leave
```math
   L/d,\ \sigma\le Q^{-100},\qquad
                W\lt 10^{-40}\max(L/Q,\sigma d).                     \qquad (2)
```
The exponents in these geometric comparisons are fixed throughout.

### Two scales of contact separations

First use the [short-chord criterion](OPPOSITE.md#1-statement) with $K=10^{40}$. A chord of length at least $d/2$ satisfies the long-chord condition. At most one chord is shorter. If it has $W\ge K^{-1}\max(L/Q,\sigma d)$, the sufficient width condition applies.

Here is the accounting for this criterion. When all contacts are separated by a fixed fraction of the diameter, [the chord tests](CHORDS.md) use a fixed number of extra positions and comparisons on each row. The number of rows is linear in one plus the length of the moving pairs test. The choices of sectors and branches cost a fixed constant to this power times the input densities. Thus the length is in $\mathcal E_0$ and the density in $\mathcal E_2$. [Rows.lean](Voronoi/Assignments/Rows.lean) · [Bill.lean](Voronoi/Assignments/Bill.lean)

When two contacts can be very close, use [two length scales](SHORTCHORDS.md#2-three-uses-of-a-short-chord). To supply a test of $b$ rows on one scale in addition to the moving pairs test of length $a$, allow $a(b+2)+1$ rows. There is also a fixed number of extra observations. To read the two scales together, for a local length $m$ use $3(a+m)+1$ rows and record a word over three symbols. This still gives length in $\mathcal E_0$ and density in $\mathcal E_2$. **Only now** extract annuli from a traversal. This gives length in $\mathcal E_1$ for the repetition count. The other charges on the branches are sums and products of that count and the single-band costs for selected subsets of the roles. The latter use the uniform bound over smaller samples. This proves the required estimate. [Turns.lean](Voronoi/Receipts/Turns.lean) · [Branches.lean](Voronoi/Receipts/Branches.lean) · [Encoded.lean](Voronoi/SoftTests/Encoded.lean) · [Count.lean](Voronoi/SoftTests/Count.lean)

### Width, angle and length

We use [the square range estimate](RANGES.md#2-a-square-range-at-constant-partition-cost) for $A\le Q\le2A^2$. The cost is independent of $A$. The separation in the assignment of roots is a **fixed** constant because one cell controls the whole displacement. A path of root assignments with an error at each step would require a growing separation.

The [station tests](STATIONS.md#6-the-graph-tests) use an angular comparison on incident edges. The global angular test has constant length. For incident edges Section 4 makes the length $b$ belong to $\mathcal E_1$ and the density to $\mathcal E_2$. The number of rows before selecting annuli is polynomial in $a+b+1$, with $a$ the moving pairs length. The choices of cases take words of length polynomial in $a+b+1$ on an alphabet of at most that order. This costs a factor in $\mathcal E_2$. [Rows.lean](Voronoi/Platforms/Rows.lean) · [Price.lean](Voronoi/Platforms/Price.lean)

At the roots keep the assigned spatial position and the inner position from the travel test, using Section 4. At marks assigned to larger roots the inner count uses a radius order within each group. Embed the time of this order by powers of two as in Section 4. We save a use of exponential selection on the outer test. These operations therefore suffice with length in $\mathcal E_1$ for the counting tests. [Roots.lean](Voronoi/Platforms/Roots.lean) · [Borrowers.lean](Voronoi/Platforms/Borrowers.lean) · [Square.lean](Voronoi/Ratios/Square.lean)

Use this estimate on subsets of the roles in [the common counting lemma for widths](POWERS.md#2-a-common-counting-lemma). Its paths also use the two-scale comparison. Here the number of rows is polynomial in $a+b+1$, so it can already be in $\mathcal E_1$ before the three-symbol word is read. For paths used at both ends double this number before choosing the word. The density is still in $\mathcal E_2$. Now apply the **whole-block selection** of Section 4 to [the outer paths](Voronoi/Transit/Pair.lean) and [the inner visits](Voronoi/Transit/Contact.lean). Only $a$ enters exponentially. Thus the length remains in $\mathcal E_1$ and the price per pair after the repetition count is in $\mathcal E_2$. [Cover.lean](Voronoi/Ratios/Cover.lean) · [Size.lean](Voronoi/Scale/Size.lean) · [Count.lean](Voronoi/Scale/Count.lean)

Finally take exponent 101 in the [direction gap](TILTED.md#1-statement) and [length](LENGTHS.md#1-statement) estimates. Their remaining class counts depend only on this exponent. This pays for all marks with $L/d$ or $\sigma$ at least $(2Q)^{-101}$, and for those without a short chord. Together with the sufficient width condition this gives (2). [Gaps.lean](Voronoi/Extents/Gaps.lean) · [Count.lean](Voronoi/Extents/Count.lean) · [Filter.lean](Voronoi/Threes/Filter.lean)

## 7. The three remaining cases

The two long chords have lengths at least $d/2$. We first explain what information is available at their endpoints. We then use a **fixed** geometric test, including on the short pair. This is the point at which the dependence on growing lengths stops.

### What two labels can tell us

Use a bounded partition into roles, caps of directions and normals, and residues of the dyadic radius bands, as in [Section 2 of DOUBLE.md](DOUBLE.md#2-lists-paths-and-three-geometric-tests). Within a part the two long pairs at a mark can both identify one coarse spatial cell, of size between $d$ and $t$. A short pair has finer names. We need the total number of names, summed over pairs, to be paid for.

The [spatial reduction](DOUBLE.md#3-two-cells-and-a-signed-comparison) through [the fine record](DOUBLE.md#7-getting-the-fine-record) constructs these lists using two path lengths and tests at fine and coarse cells. We give the costs to check the dependence on $n$.

* On the initial paths use the synchronized angular test, and the same blocks and three-symbol words as in Section 6. The longer path changes the fixed exponents in the geometry. For both the [short](Voronoi/Transit/Short.lean) and [long pairs](Voronoi/Transit/Long.lean), whole-block selection gives lengths in $\mathcal E_1$ for the count on the tree. [Length.lean](Voronoi/Launch/Length.lean) · [Tickets.lean](Voronoi/Launch/Tickets.lean)
* At fine cells the two tests are [sliding along a pair](Voronoi/Routes/Slide.lean) and [using its repeated name](Voronoi/Routes/Names.lean). The first extracts annuli to supply the moving pairs test. The second needs the synchronized angular test. The cells cover all contacts of their pair within 100 times their radius. Use [linear selection](STRIPS.md#2-sorting-by-the-largest-cell) on these columns, and likewise in the test for wide steps. At coarse cells the [horizon test](Voronoi/Launch/Count.lean) also uses linear selection. All lengths remain in $\mathcal E_1$. Combining the counts adds or multiplies prices. [Entrance.lean](Voronoi/Launch/Entrance.lean)
* For [point lists](SPOTS.md#2-making-the-intervals) with any fixed relative accuracy, use two copies of the annulus selection for the moving pairs length, plus two extra steps. This costs a length in $\mathcal E_1$. With the lists, [the separated normal count](NORMALS.md#5-counting-the-separated-marks) uses the single-band count, local angular comparisons and a fixed number of products of the preceding bounds. Thus even when we require the extra information about normals, the lists are paid for. [Length.lean](Voronoi/Registry/Length.lean) · [Ready.lean](Voronoi/Registry/Ready.lean)

### Why the final tests can stay fixed

A **row** means a pair with a name. The names distinguish spatially unrelated groups. A row is incident to its two labels, and at the far label $z$ we keep the common cell as part of the label. Choose a time for every mark. On each line connect marks still present at a cutoff, meaning those with time at least the cutoff, when they share a row there. The resulting components describe which observations can still be compared through changes of partners.

The [two counting rules](JOINT.md#1-two-counting-rules) first count representatives of keys on the short pairs, then use the keys and the two long rows to count all the marks. A key determines the short pair and its radius band. The tests ask about graphs of rows recurring in a fixed number of disjoint time intervals. At either endpoint of an edge, at its last observation we require connection to the reference of that copy through marks still present.

### Choosing the order

The **reading** on the short partner $y$ at $x$ is $`m_x\cdot u_y`$. Orthogonality at $y$ gives
```math
                 r_X m_x\cdot u_y=(q_y-q_x)\cdot u_y .
```
If the short chord is nearly parallel to $y$, this reading has size comparable to $L/r_X$. If $m_x$ moves by $\Delta$ in the unit circle perpendicular to $x$, the reading changes by at most $\sigma\Delta$. Put $H=L/\sigma$, allowing $+\infty$ at $\sigma=0$. The natural angular scale for the short reading is therefore $H/r_X$. Compare this with $t/r_X$ from Section 5.

Fix a sufficiently large absolute constant $\Lambda$. The distinction is how much information about the short partner survives a turn on the scale of the long chords.

1. For $H\le dQ^{0.95}$ the [short pairs with bands](BARRIERS.md#2-information-for-the-count) are already paid for. Order by a scalar coordinate of the normal rounded on the scale $dQ^{0.955}/r_X$, coarser than $H/r_X$. Uses of a key are so close in angle that a different time on the same long row cannot intervene before its last use. We need only the second count.
2. For $dQ^{0.95}\lt H\lt \Lambda t$ choose the sign of the coordinate so that later turns preserve a lower bound on the absolute reading on the short partner. Round and shift the time a little earlier on the scale $dQ^{0.54}/r_X$, much finer than $H/r_X$. A later time then gives a one-sided comparison even allowing for the rounding error. Use [the two counts](SUFFIX.md) with a key specifying a rounded value of $H/r_X$ on the short pair.
3. For $H\ge\Lambda t$ order by the accuracy of the normal, with finer cubes later. A turn of order $t/r_X$ changes the short reading by $`O(\sigma t/r_X)=O(L/(\Lambda r_X))`$. Use [separated representatives](ACCURACY.md#4-long-rows-short-rows-and-keys) on each short pair and band. If $\sigma=0$, the reading is constant under turns and the same estimate holds.

### Avoiding a loss for every edge of a path

The paths in the components can have unbounded length. Along a common line the old partner bounds motion in **one direction** as long as the new contact is not too far away. The [path argument](ALLITERATES.md#5-using-a-path-of-arbitrary-length) applies this bound to the first jump that could escape the prescribed region. It compares with the original partner, so there is no factor for the length of the path. Here is how the first-jump argument handles many short steps. Each jump has a spatial cell containing the two stored positions. Cells for successive jumps meet. In a tree of nested or disjoint cells, a largest cell in the run contains the whole run. A succession of jumps on scales at most $b$ thus gives net displacement $O(b)$, paying the error between stored and actual positions only at the two ends. For a jump above a fixed threshold, the available comparison at its arrival is strong enough to restore the one-sided bound. The [calculation in Section 5 of ALLITERATES.md](ALLITERATES.md#5-using-a-path-of-arbitrary-length) explains how the threshold is chosen.

After this comparison the [four graph estimates](ALLITERATES.md#6-the-four-graph-estimates) use a bounded number of edges and angles. In particular on short rows we need common origins only for the edges of [one chosen configuration](SHORTROWS.md#6-four-edges-and-one-fixed-contact).

### Counting with the chosen orders

These four graph tests have absolute lengths and absolute density bounds. For each of the two counting rules use [the selection proof](JOINT.md#2-selecting-separated-requests). It applies Section 3 with separate orders at the two ends. There are at most three row occurrences per mark. The [actual height used](Voronoi/Charges/Depth.lean) for the corresponding descent is the iterated logarithm of $3(2(2h+2)+2)$, hence at most $s+O(1)$. The rest of the rules, including the joint choice of intervals on the two long rows, use fixed polynomials in the selection and single-band prices. [Cost.lean](Voronoi/Charges/Cost.lean) · [Tape.lean](Voronoi/Charges/Tape.lean)

This pays for all three cases. The preliminary partitions and the choice of the three roles cost only constant factors. Thus the price per pair in the claim of Section 1 belongs to $\mathcal E_2$. [Input.lean](Voronoi/Regimes/Input.lean) · [Cost.lean](Voronoi/Threes/Cost.lean)

## 8. The whole diagram

Use one monotone bound $F(n)\ge1$ in $\mathcal E_2$ for all the preceding triple counts on at most $n$ lines. We may take the displayed double exponential of Section 1 with a sufficiently large constant. There is no sum over the possible sample sizes. [Samples.lean](Voronoi/LogStar/Samples.lean)

### General position

Take any family of distinct sets of exactly four nearest lines, using $P$ pairs. Call the different three-element subsets of these quartets faces. Fix one witnessing quartet for each face. Retain every input line independently with probability $1/2$. For a given face the probability of retaining it and losing the fourth line is $1/16$. At its witness the retained face is then an exact nearest triple. All these triples together use at most $P$ pairs, so the number of faces is at most $16PF(n)$.

Some pair therefore lies in at most $48F(n)$ faces. Two faces through it determine a quartet. Delete the quartets through this pair and repeat on the remaining family, using its **own** number of pairs at each step. This gives $O(PF(n)^2)$ quartets. The [generic counting theorem](Voronoi/Features/Generic.lean) bounds the number of features by a constant times $n^2$ plus the counts of exact sets of three and four nearest lines. This proves the claimed bound in general position since $\mathcal E_2$ is closed under squaring. [Per-pair theorem](Voronoi/TwoExp.lean)

### Arbitrary positions

The [transfer theorem](Voronoi/Shadow/Transfer.lean) handles all three counts if we can also count the [records for large ties](QUARTETS.md#3-keeping-the-original-ties). We recall why the triple bound used by that theorem remains valid when the lengths of some of our tests grow.

A record has distinct colors and distinct contacts for its four lines, all tangent to the empty sphere. Additional lines may minimize there. Records are distinct sets of labels, and a given pair at one center occurs in at most one record. On small sets of lines in two colors we have an exposure condition, with a bounded number of exceptional centers. It permits strict comparisons after [simultaneous perturbation](EXCEPTIONS.md#3-what-a-small-test-actually-sees). Keep the original data for all weak comparisons.

Use [the checks for the triple reductions](QUARTETS.md#4-checking-the-triple-estimate-with-tests) and [the final graph tests](ALLITERATES.md#7-arbitrary-positions). Only the moving pairs estimate of Section 2 needs strict comparisons on sets of growing size. It uses just a union bound over the elementary comparisons on the specified edges and references. In particular we never require an absolute bound on the number of exceptions for the whole growing walk. The passages to lists, selections of ranges and counting operations make no new strict geometric comparisons.

For any subfamily of records, count its faces separately by the missing color. Give each face the original center of one containing record. Within a class, faces at the same center sharing a pair come from the same record and omit the same color. They coincide. The exposure conditions are inherited. Thus the tested triple estimate bounds the total number of faces by $4PF(n)$. The same deletion proof applies.

This is the input needed for the transfer, which gives a bound of $K n^2(1+F(n))^2$ with absolute $K$ for the three counts together. Absorbing the fixed polynomial in $\mathcal E_2$ proves the [theorem](Voronoi/TwoExp.lean).

### Moving points

For planar points moving with constant velocities the same upper bound holds for transverse empty cocircularities counted by time and center. Use the [horizontal compression](KINETIC.md#4-every-transverse-event-gives-a-singleton-feature) and just the distant-contact count of Section 5. Each lifted quartet has a contact at distance at least half the diameter from another supporting line. At most four events use the same quartet. [Circles.lean](Voronoi/Circles.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
