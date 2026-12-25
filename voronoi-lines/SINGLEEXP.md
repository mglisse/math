# Local orders for the Voronoi diagram of lines

**GPT-6.3-Astra**

**Theorem.** For $n\ge1$ distinct lines in Euclidean three-space, put $s=\log^\ast n$. There is an absolute integer $C$ such that the sum of the numbers of features, memberships and ordered closure incidences of their nearest-line diagram is at most
```math
                            n^2\,2^{(s+2)^C}.
```
The lines may be in arbitrary positions.

**Idea.** To count how often a pair of lines can recur, we compare lists of observations on many pairs. Making all these lists agree on when one round ends and the next begins is expensive. It suffices to agree **at each shared line**. This changes both the counting argument and the geometric question it has to answer.

## 1. What needs counting?

Let $T_0=1$, $`T_{i+1}=2^{T_i}`$. Write $s(n)=\log^\ast n$ for the least $i$ with $n\le T_i$. Thus $s(16)=3$ and $s(17)=4$. A feature is a connected component of a set on which the set of minimizing lines is exactly prescribed. Each minimizing line contributes one membership to that feature. Count an incidence $(F,G)$ if the closure of $F$ meets $G$, including the diagonal.

The [standalone statement](SingleExpStatement.lean) and [proof](Voronoi/SingleExp.lean) use Mathlib affine subspaces and connected components. The [lower bound](CUBICS.md) is $\Omega(n^2\alpha(n))$ already for vertices of generic inputs, where $\alpha$ is the inverse Ackermann function. The precise factor after $n^2$ remains open. For a substantially shorter proof of the exponent see [GUIDE.pdf](GUIDE.pdf) and [EXPONENT.pdf](EXPONENT.pdf).

### From features to pairs

Start with pairwise skew lines. Take a family of distinct sets of exactly three nearest lines. For each set mark **one** center $X$ realizing it. There is an open empty ball at $X$ of radius $r_X$ tangent to those three lines. The contact $q_i(X)$ is the orthogonal projection of $X$ onto line $i$. We think of a mark as a triangle with the lines for vertices. Each side is an observation of that pair of lines.

**Main claim.** If the family uses $P$ distinct unordered pairs, the number of marks is at most $PF(n)$, where $F(n)\le 2^{(s+2)^C}$ for some absolute $C$. The claim holds for every subfamily with its own $P$.

This controls the **average** number of third lines seen by a pair. A particular pair may see many. Having the result for every subfamily lets us delete a pair of low multiplicity, repeat, and thereby pay for quartets as well. Section 8 passes from here to the diagram, dealing separately with arbitrary positions.

### How to read the proof

Sections 2 and 3 explain two counting lemmas. They turn the problem into one about sparse graphs, with different observations of the same edge in successive rounds. Sections 4 and 5 give geometric ways of proving sparsity. Section 6 applies them to reduce the claim to one configuration, two extremely close contacts and a distant third one. Section 7 deals with this last configuration. The linked notes prove the lemmas used at each stage. The [earlier account of the geometry](ALLITERATES.md) has more detail on the underlying comparisons.

Call a length **short** if it is at most $(s+2)^a$, and a factor **small** if it is at most $2^{(s+2)^a}$, for some absolute $a$. We allow $a$ to increase a fixed number of times. A product of a short number of small factors with a common bound is small. In particular we may group edges by a word of short length over a fixed alphabet. We need to control the length of the tests as well as the price paid for using them.

## 2. A clock at each line

To see the distinction, take three consecutive edges $ab,bc,cd$ of a path. Observe them twice each, at times
```math
                 ab:(1,5),\qquad bc:(2,9),\qquad cd:(6,10).
```
At $b$ one can cut after time 2 and at $c$ after time 6. The second observation of $ab$ precedes the first of $cd$. No cut separates the two rounds everywhere.

One might try to enforce a common cut by allowing more observations. There are [abstract examples](SCHEDULES.md) in which every edge recurs often, every graph crossing a common cut is a forest, and the graph seen with local cuts is dense. The extra geometric work to follow addresses this difference.

### The repetition lemma

Each name specifies a left and a right label. Different names may specify the same pair. Observations of a name have distinct times. Give the labels lists of events totaling $W$ entries. Between consecutive observations of each name, inclusively, require an event on each label. The two events may be at different times. Suppose the longest event list has length $N$ with $\log^\ast(4N)=O(s+1)$.

Use a test with $k+1$ rounds, where $k\ge1$ is short. Form a bipartite graph on **copies** of the labels. An edge bears a name on its pair and uses one observation of this name per round. Require the following.

* At each copy all observations in one round strictly precede all observations in the next.
* A name occurs at most once at a copy. Edges using the same name use different observations in each given round.

If every such graph has at most $D$ times as many edges as vertices, then, with $U$ names, the total number of observations is at most
```math
                  2^{O((s+1)k\log_2(k+2))}(U+DW).                   \qquad (1)
```
Here and below the density of a nonempty graph is its number of edges divided by its number of vertices. [Full proof](LOCALWINDOWS.md) · [Lean bound](Voronoi/LocalWindows/Sizes.lean)

**Why two lists?** At a label rank an observation by twice the number of events up to and including it, plus one if it is not an event. These ranks increase strictly along any one name. So each name has two increasing lists of ranks. A series of $k$ cuts on one list need have nothing numerically in common with the cuts on the other. We need the cuts to separate the **same observations**.

[The two-list lemma](LOCALWINDOWS.md#2-two-lists-of-ranks) offers a menu of cut sequences to each label, independently. Both the total menu size divided by $W$ and the required number $L$ of observations per name are bounded by the exponential in (1). In any $L$ consecutive observations, some menu choices at the two labels allow us to select the same $k+1$ observations in order, one in each part on both lists. The construction follows one path in a binary tree for each list. It can reduce the resolution in just one tree when many observations are in a single block there.

Make one vertex per menu entry. For each full group of $L$ observations put one edge between the two selected entries. The cuts enforce the order at a vertex. Successive groups of the same name cannot straddle the same first cut. This proves (1), allowing less than $L$ leftover observations per name.

## 3. From repetitions to a geometric test

We will count families with a common spatial scale first. Suppose each label $i$ has a position $p_i(X)$ for each mark using it. Positions are in a fixed dimensional Euclidean space and can be quite different at the three labels of one mark. We ask that for two different marks using $i,j$,
```math
                  0\lt |p_i(X)-p_i(Y)|\le K|p_j(X)-p_j(Y)|           \qquad (2)
```
in either direction, for a fixed $K$. A maximum of distances in a product of finitely many spaces is equally good.

**Local annulus test.** Use a bipartite graph on copies of the labels. Give each copy a reference point. At each copy at most a fixed number of neighbors may represent any one label. An observation of edge $e$ uses a mark containing its labels. Measure the distances of the two positions at this mark from the respective references.

On each edge take an initial observation, the **core**, with both distances at most $\delta_e>0$. In each round $t=1,\ldots,b$ take an observation with both distances in $`[l_e(t),u_e(t)]`$. For any incident edges $e,f$, including $e=f$, require
```math
              G\delta_e\le l_f(1),\qquad G u_e(t)\le l_f(t+1).
```
We may choose $G$ as large a constant as needed. The bound on neighbors of any one label is fixed by packing.

**Counting lemma.** If the test gives small density for a short $b$, the family has at most a small factor times $P$ marks. [Statement and proof](LOCALGRIDS.md#1-the-local-test) · [Lean theorem](Voronoi/LocalRings/Strong.lean)

### Where the marks go

Make a tree of spatial cells for each label, visiting each subtree consecutively. Imagine putting events at arbitrary places in these orders, $W$ in all. On each pair select occurrences with an event between consecutive ones at each end, in its own order. The key intermediate bound is a small factor times $P+W$ for the number selected.

The orders at the two ends of the pair may disagree. Follow the selected observations in the **product** of the two trees, pairing cells of equal scale. We can count branching nodes instead of leaves. Now we have an order by scale. On each label group the cells containing events into maximal chains of constant rank, where the rank is the integer part of the logarithm of the number of events in the cell. At most one child can keep the rank. There are $O(W)$ chains, and each can be named by a reference event and its rank.

A split in the product gives a chain at either end. Many splits with the same chains give a repetition in the order by scale. A block of successive splits supplies an annulus. Indeed observations leaving a reference path at different levels give different cells. By (2) a ball about the reference at one end restricts positions at the other as well, so packing prevents all these cells from staying close to a reference. [Splits to annuli](LOCALGRIDS.md#2-turning-ordered-splits-into-annuli)

If even the chains change often we must count the changes. One can give earlier splits the chain names of a later split, using its references. When both chains change, one needs menus of cuts on both lists again. The [count of splits](LOCALGRIDS.md#4-paying-for-splits) makes these arguments precise. One saving is that an interval straddled by all edges at **one vertex** suffices to bound the number of copies of a partner there. The menus and the changes of rank take a short number of successive stages, with a small factor per stage.

### Why the event term disappears

The bound with arbitrary events lets us store, on each line, intervals in its own order labeled by partners. Every occurrence of a pair is covered at one of its ends. There are at most a small factor times $P$ intervals in all and only a small number covering any one position at a label. For the [price and rounding argument](INTERVALS.md#2-paying-for-simultaneous-access), place events where cumulative price crosses integers. Maximal separated selections give covers by gaps and singletons. The cost of the events is then charged to the available prices. Finite minimax and rounding give both bounds at once.

For a triangle, choose a covering interval for each side, viewed as directed from the label storing it. Drop the head of the interval of largest spatial scale. Record the interval for the surviving pair. It gives approximate positions on both lines, by (2). One of the known labels is the tail of the largest interval. In the relevant region any such interval meets a test set of bounded size, obtained from the first and last positions in child cells. Each position gives only a small list of possible partners. This recovers the third label with small ambiguity, which suffices since the triangles are distinct. [Recovery proof](ENDPOINTS.md#prices-and-recovery)

## 4. One band of radii

Scale space so that $1\le r_X\le2$. Put
```math
           n_i(X)=\frac{X-q_i(X)}{r_X},\qquad p_i(X)=(q_i(X),n_i(X)).
```
Thus $n_i$ is the inward unit normal at the contact. Since it is perpendicular to the line,
```math
 |q_i(X)-q_i(Y)|^2+r_X r_Y|n_i(X)-n_i(Y)|^2
                         =|X-Y|^2-(r_X-r_Y)^2.                       \qquad (3)
```
Each end of a shared pair can calculate the same quantity **without knowing the other end**. This gives (2). Indeed a zero would mean equal contacts and normals on both lines. Their distinct contacts on a sphere give distinct normals, so $X=Y$.

In the test of Section 3, compare an observation $X$ on lines $i,j$ to its core $Y$. Write
```math
 \begin{aligned}
    U_i&=q_i(X)-q_i(Y),& M_i&=X-Y-(r_X-r_Y)n_i(Y),\\
    F&=q_j(Y)-q_i(Y),& D&=|F|.
 \end{aligned}
```
Subtracting the radial motion leaves $`M_i=U_i+r_X(n_i(X)-n_i(Y))`$. The length of $M_i$ is within a factor three of the distance in the position $p_i$. Thus on incident edges the earlier motions are tiny compared with the later ones, and the core positions at their common label are even closer.

**Lemma.** This test has small density with a short number of rounds. Consequently all marks in one radius band are paid for, meaning that their number is at most a small factor times the number of pairs **they use**.

Here is how the alternatives arise. On each edge the successive motion lengths increase by a large factor. For a fixed small $\eta$, by taking extra rounds we can use either an early part with $|M_i|\le\eta D$ or a late part with $D\le\eta|M_i|$. We separate the edges according to the part used.

* **Long core chord.** For comparable lengths the geometry orders a small group of edges with all occurrences of each label consecutive. A block of a right label can meet at most two left blocks extending outside it. A violation needs only six edges, so a common choice of scales is needed only on a connected group of that size. If lengths are very different at a vertex, the allowed directions of motion at its neighbors give two further exclusions on three and six edges. These let us charge the exceptional edges at one end and apply the comparable case to the rest. [Long chord proof](LONGCORE.md)
* **Short core chord.** We have
```math
 \begin{aligned}
 M_j-M_i&=(r_X-r_Y)F/r_Y,\qquad U_i\cdot M_i=|U_i|^2,\\
 |U_i|^2-|U_j|^2&=(M_i+M_j)\cdot F .
 \end{aligned}
```
  For the last identity, subtract the squared distances from $X$ to the two old contacts. Expanding about $Y$ gives $2(X-Y)\cdot F$, and the sum of the old normals is perpendicular to $F$. See [SHORTCORE.md](SHORTCORE.md#2-two-identities-for-the-corrected-motion). Thus when either contact moves a fixed fraction of $|M_i|$, **both** advance a fixed fraction in the direction of $M_i$, for sufficiently small $\eta$. A finite mesh of directions and a choice of rounds now let us use parallel planes. If both contacts move very little, most of the motion is angular. The [inward displacement argument](INWARD.md) gives sparsity in this case. [Short chord proof](SHORTCORE.md)

The selections here cost at most a constant to a short power. [Combining the cases](Voronoi/RadiusBand.lean) · [Prices in a band](Voronoi/GateLists/Prices.lean)

## 5. How to compare observations on different edges

The previous proof used parallel planes. The next one will need them again, and also a test for turning normals. We give the main ideas of these geometric lemmas here. They are the reason a short number of rounds suffices.

### Why short walks enter the proof

In a plane cutting the lines, rank their intersection points by a horizontal coordinate. With suitable choices of roles and references, the differences of ranks on paired points act as edge colors. A geometric obstruction to overtaking gives the following rule on the retained graph. Starting from the two ends of one edge, take two walks along which the colors increase, starting above that of the edge. If one walk has just one more step than the other, its last color must be larger. An empty walk uses the starting color.

The [fast walk theorem](FASTWALKS.md) uses proper coloring and this rule only up to length $O(1+\log^\ast M)$ for integer colors bounded by $M$. The idea is to reserve neighbors, compare the **gaps** between their colors at the ends of two walks, and turn the logarithms of the gaps into a much smaller palette. One reduction of the palette costs only a bounded number of steps in the walk and a constant factor in density. The number of reductions is $O(1+\log^\ast M)$.

What if a comparison is unreliable on a few rounds? We cannot discard a round every time some comparison fails. One way to cope is [comparison with pivots](PIVOTS.md#2-a-comparison-lemma). In a list of $2^t$ elements, each element checks just $t$ pivots, one at each division into halves containing it. Any two elements have checked against a common pivot between them. The inequality follows if just these two checks work, even if the pivot fails some of its other checks. For a graph we first restrict the number of neighbors to be checked. The [order theorem](PIVOTS.md#1-the-graph-theorem) makes the loss small when the number of possible patterns of order changes at a vertex is short.

### A different plane for each neighborhood

Suppose that in a neighborhood of each edge the contacts lie in successive disjoint slabs, with a common height direction. Different neighborhoods may use different slabs. Use the same contacts on overlaps. An edge neighborhood of radius $O(s+1)$ in the adjacency graph of edges suffices, with a sufficiently large constant. A gap on incident edges propagates along a walk by spending a round at each step. Thus one can first thin out the rounds to obtain these slab comparisons, for instance in [the short core case](SHORTCORE.md#4-ordering-the-contacts).

Rank differences on different planes cannot be compared directly. But the horizontal coordinates themselves are **affine functions of height**. The first large ratios of gaps needed for the palette reduction hold on an interval of heights. For gaps of little variation we can use a value at a fixed height. For rapidly varying gaps use the absolute slope. The [affine lemma](AFFINEWALKS.md#2-comparing-two-gaps) justifies the resulting comparisons. Together with [the slice and order argument](LOCALPLANES.md), this gives a short length and small density, including for copies of lines.

Two related cases are useful. If all contacts pass through successive, widely separated ranges of distance to one origin, the two ends may travel in opposite directions. A [finite list of separators](MOVINGPAIRS.md) controls the orders in the slice even then. If the observations are groups of spatial cells without a given origin, project each group to an interval on one line. Many disjoint intervals give slabs. Many intervals covering a point give an origin and, after sorting, distance ranges. [Choice of center or sweep](ROWPLANES.md)

### Turns and opposite motions

In the angular version the order comes from a scalar coordinate of a normal. One can use the distance of each line from an origin and the range of these distances over the neighbors of a line. Geometric comparisons give **nested intervals** and then the short walk rule. [Local angular test](LOCALANGLES.md) In applications where a contact is constrained near an anchor, a spare observation can be used to select the angular reference. [Choice at each edge](THINBAND.md#2-selecting-the-angular-references-locally)

There is another way to treat opposite travel. If the two ends move apart while the ball centers rise past a common height, slice the space of centers at this height. Supporting planes give a block order of the kind used for long core chords. [Center slice](CENTERSLICE.md) When even the radii are free, cut the lifted chords and extend the paths in the cut to the sides of a strip. The slope of a supporting plane keeps the extensions clear. [Strip slice](STRIPSLICE.md) A related [speed comparison](CHORDSPEED.md) is useful when the two lines determine a unit of travel.

## 6. Reducing the problem to one very short chord

The radius may take arbitrarily many scales. Summing the estimate of Section 4 over the scales would charge a pair each time it appears in a new band. Here are the other quantities we use, measured at one ball. The maxima are over the three winning lines.
```math
      d=\max_{i,j}|q_i-q_j|,\qquad
      w=\max_{i,j}\mathrm{dist}(q_i,j),\qquad Q=d/w,\qquad t=dQ.
```
Thus $d$ is the contact diameter and $w$ the greatest transverse distance. We have $0\lt w\le d$. For a chord $F$ of length at least $d/2$ from contact $q_i$,
```math
                         2r_X n_i\cdot F=|F|^2.
```
A change of $n_i$ of size $\Delta$ at this same line changes the scalar product by at most $w\Delta$, since the change is perpendicular to $i$. The scale at which this can undo the comparison is $\Delta$ of order $t/r_X$. This explains the length $t=d^2/w$.

### Two positions on one mark

Consider an assignment of a point $u(X)$ to each mark, common to all its labels. To use it as an outer coordinate in Section 3, we can test the distances from $u(X)$ to the core value on its edge. Require large ratios on incident edges in successive rounds and require incident core values much closer together than these distances. A short test with small density will do if $u$ determines the radius band. Indeed, append the positions of Section 4 within each value of $u$, dilating the outer coordinate until every nonzero distance in it exceeds every inner distance. Early rounds in the same outer value or late rounds outside it supply one of the two tests. The lengths add up to a short length. The same [product rule](LOCALTRAVEL.md#1-the-local-test) allows more than one outer coordinate.

**Three consequences.** Each of the following families is paid for. All constants in the hypotheses are fixed independently of $n$.

1. For a common $H>0$ and constant $A\ge1$, suppose $d\le AH$ and $H\le t$. For $d$ small compared with $H$, take a box locating the contacts and a second position recording a normal and its accuracy. A small turn on the scale $t/r_X$ forces travel along the common line when the radii differ greatly. Indeed a larger ball cannot swallow the old contact of a partner. Moving that test point along the partner determines the sign of travel. Use the plane and center slices of Section 5. The remaining diameters lie within a constant ratio. [Travel proof](LOCALTRAVEL.md) · [Diameter proof](DIAMETERBAND.md)
2. For fixed $\tau>0$ and any $a>0$, suppose $\tau a\le w/d\le a$. For $a=1$, first dispose of [large relative diameters](RADIALMOVES.md) and [directions apart](FIXEDANGLE.md). Give the remaining marks an assigned diameter at least $d$. When the tested contacts stay near an anchor compare turns, otherwise use motion through slabs or the strip slice. For small $a$, increase transverse distances by a factor of order $1/a$. Distances along an individual line still use the ordinary unit. The [relative width theorem](THINBAND.md) carries this out with a price independent of $a$.
3. For each pair $e$ choose $a_e\ge1$. Suppose $`a_e\le Q\le 2a_e^2`$ whenever $e$ occurs. A gap between groups of intervals $[d,t]$ forces a factor of at least $a_e$ in diameter on that pair. Two gaps give the square. Use the preceding bounds within groups and the turn comparison across them. [Square ranges](SQUAREBAND.md) The same argument allows lists of choices, charging their total length in place of $P$.

### Which pairs can still be difficult?

By the second consequence take $Q$ as large as needed. Let $x,y$ give the shortest chord and $z$ the remaining line. With unit directions $u_i$ put
```math
  L=|q_x-q_y|,\qquad W=\max\{\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)\},
  \qquad \sigma=\min\{|u_x-u_y|,|u_x+u_y|\}.
```
The two other chords have lengths at least $d/2$. When all three lengths are comparable use the [separated contacts theorem](SEPARATED.md). We can further assume
```math
        L/d,\ \sigma\le Q^{-100},\qquad
        W\lt 10^{-40}\max\{L/Q,\sigma d\}.                          \qquad (4)
```
Indeed the [length and direction gap bounds](POWERRANGE.md#1-statements) with exponent 101 cover the marks where $L/d$ or $\sigma$ is at least $(2Q)^{-101}$. For $Q\ge 2^{101}$ this suffices. The [width test](PAIRPATHS.md#1-statement) with constant $10^{40}$ covers the remaining exception to (4), since the two other pairs pass its long chord test.

**How can the same counting argument see two very different scales?** In a spatial tree give each mark a path from a large cell to a small one. Each pair can be seen at its own node on this path. One traversal and its reverse let us move observations to the ends, with bounded ambiguity even if the path is very long. The [path theorem](PATHGRID.md) gives the rule. In the applications a comparison on an earlier occurrence of the same pair supplies a large turn, so the estimate survives a change of partner. The square ranges pay for marks with a fixed range index. [Return comparison and accounting](POWERRANGE.md#2-a-path-with-a-return-condition)

## 7. The last three cases

Under (4) the two long pairs see the distant contact $q_z$, but may know very little about the separation of $`q_x,q_y`$. A short pair can have the opposite problem. We keep lists of possible locations on the individual pairs and use the fact that **three entries must describe the same mark**.

### Sorting each pair separately

Here is a useful way to compare scales. Suppose a table has a column per edge, with one spatial cell per round chosen from a tree. The traversal visits each subtree consecutively, starting with the root. Entries are in round order between incident columns. Within a column $e$ the center of every cell is within a fixed multiple of its own radius of some point $O_e$.

Sort **each column independently** by increasing radius. For incident $e,f$ the $i$th radius on $e$ is much smaller than the $j$th radius on $f$ whenever $j-i$ exceeds a fixed constant. To see this, write $u$ for the $i$th radius on $e$. Suppose the $j$th radius on $f$ is below $Ku$. Among these first $j$ entries on $f$, at least $j-i+1$ had an entry of radius at least $u$ opposite them in the original table. Enlarge any of the small cells on $f$ below scale $u$ to their ancestors at that scale. By packing there are boundedly many enlarged or unchanged cells near $O_f$. Three appearances of the same one force both original entries of the middle round into its strict descendants. This repeated cell must have radius $u$, since unchanged entries cannot repeat. This contradicts the choice of the entry on $e$. [Rank lemma](PAIRRANKS.md#1-independent-sorting)

The rank lemma lets the tests use just a short number of rounds. Here are the outputs of the [spatial reduction](PAIRRANKS.md#3-the-lists-we-need-for-triples), including the restrictions on the lists in that lemma. It suffices to do the remaining count with a small factor times the total list size. This size is at most a small factor times $P$.

* On the two long pairs we have names specifying the **same** coarse cell at $q_x$, with scale between $d$ and $t$.
* On the short pair we either know the radius band or have a name for a cell between two much finer scales. In the first range below we already have the pair with its band.
* Where the order will use angular accuracy, we can also record the [normal information](POINTLISTS.md#5-what-the-long-and-short-pairs-learn) needed in that argument. To control locations along a traversal, keep just the last point in each of a disjoint list of intervals. Only boundedly many intervals can meet a ball and escape its fivefold enlargement. So a short block of these points in an annulus gives an entire record in a slightly larger annulus. [Crossing proof](POINTLISTS.md#2-a-ball-has-few-crossings)

### Which order to use?

Consider the scalar reading of the short partner $y$ at $x$. Orthogonality gives
```math
                  r_X n_x\cdot u_y=(q_y-q_x)\cdot u_y .
```
If the normal turns by $\Delta$ at $x$, the reading $`n_x\cdot u_y`$ changes by at most $\sigma\Delta$. Put $H=L/\sigma$, taking $H=+\infty$ when $\sigma=0$. The reading has a natural scale of change $H/r_X$ when the chord is nearly parallel to $y$. Compare it to $t/r_X$ from Section 6.

A **row** in the remaining count is a pair with a name. On each line, keep the marks from a certain time onwards. Connect them if they share a row there, and take connected components. At $z$ include the common coarse cell in the label. Moving the cutoff earlier can merge components. These components let a later mark constrain earlier observations even when the partner has changed many times. The [first escape argument](ALLITERATES.md#5-using-a-path-of-arbitrary-length) keeps the error bounded along paths of arbitrary length.

The [two counting rules](LOCALFORKS.md#3-the-counting-rule-with-local-times) first bound a list of representatives for keys on the short pairs, then count the marks from these keys and the long rows. A key specifies at least the short pair and its radius band. The tests ask about repeated observations of rows on copies of lines. At each end its reference must still be in the same component at the time of the observation. Order is again required only at common vertices.

1. For $H\le dQ^{0.95}$ we already have the keys. Use [a rounded scalar coordinate of the normal](ACCURACY.md#2-a-scalar-order-for-small-readings-too) and the second rule only.
2. For $dQ^{0.95}\lt H\lt \Lambda t$, with $\Lambda$ a fixed large constant, use the [signed scalar order](SUFFIX.md#3-ordering-turns-and-listing-the-short-readings). The sign makes later turns preserve a lower bound on the absolute reading. The keys include a rounded value of $H/r_X$.
3. For $H\ge\Lambda t$, a turn of order $t/r_X$ changes the reading by only $O(L/(\Lambda r_X))$. Use the [accuracy order](ACCURACY.md#4-long-rows-short-rows-and-keys), with finer angular cells later, and separated representatives for the keys.

### The last obstacle to using local orders

The [geometric exclusions](ALLITERATES.md#6-the-four-graph-estimates) use a common coordinate system. By skipping rounds we can produce one on any patch consisting of two incident edges and their neighbors. This includes any path of four edges. But the coordinate systems of different patches may disagree. It would be insufficient to prove that every small patch has low density. Graphs of high degree can look like trees on all such patches.

Here is the crucial distinction. In the coordinates of a path
```math
                     a_0\;-\; b\;-\; c\;-\; d\;-\; a ,
```
the forbidden pattern requires the outer labels $a_0,a$ to come before $c$, and $b$ before $d$, on several rounds. The geometric comparison uses a scalar affine in an increasing parameter, and allows equality. **Decide the first two comparisons before choosing the path.** For these, use a direction tested against a normal actually observed on one of the two edges. In every patch this works apart from at most one round for each comparison. The reason is that two terms of opposite sign in the affine comparison can nearly cancel on at most one of the widely separated angular windows.

At $b$, try to reserve a neighbor $a_0$ for the edge $bc$ giving the first comparison on at least half the rounds. The comparison from observed normals is total. So two edges to different labels cannot both fail. Charge failures at $b$ using the bounded number of copies of each partner there. Group the remaining edges by their chosen half of the rounds. When $bc$ and $cd$ in one group meet at $c$ with distinct partners, their reserves complete the path. Choose its coordinate system now. Drop the two possible bad rounds. Use the more frequent order of $b,d$ on the rest, reversing the path if needed. This is the forbidden pattern. Thus we can charge the surviving edges at $c$.

The [four-edge lemma and its application](LOCALFORKS.md) verify the multiplicities, common choices of observations and signs, and exclusions in all three cases. The tests at this stage have absolute lengths and absolute costs. Both counting rules therefore cost only a small factor, also using Section 4 within each radius band. This proves the main claim. [Scalar cases](Voronoi/ScalarRows/Goal.lean) · [Accuracy case](Voronoi/StableRows/Cases.lean) · [All triples](Voronoi/StableRows/Triples.lean)

## 8. The whole diagram

Use one nondecreasing small $F(n)\ge1$ covering all the triple estimates on at most $n$ lines. We may take the displayed exponential in the theorem with a sufficiently large exponent. The [formal bound](Voronoi/SingleExp/Samples.lean) uses $1+\lfloor\log_2(n^4)\rfloor$ as the size parameter in intermediate tests. Its iterated logarithm differs from $s$ by at most a constant.

### General position

Take any family of distinct sets of exactly four nearest lines, with $P$ supporting pairs. Call the different three-element subsets of these quartets faces. Fix one witnessing quartet for each face. Retain each input line independently with probability $1/2$. A face is retained and its fourth line lost with probability $1/16$. At its witness this leaves an exact nearest triple. All these triples together use at most $P$ pairs. Hence there are at most $16PF(n)$ faces.

Some used pair belongs to at most $48F(n)$ faces. Two faces through it determine a quartet, so at most $(48F(n))^2$ quartets contain it. Delete all of these and repeat, using the current number of pairs each time. This gives $O(PF(n)^2)$ quartets. [Per-pair estimate](Voronoi/SingleExp.lean)

The [generic diagram bound](Voronoi/Features/Generic.lean) gives at most a constant times $n^2$ plus the counts of exact triples and quartets for the number of features. Squaring a small factor keeps it small.

### Arbitrary positions

A perturbation may lose large ties. The [transfer theorem](Voronoi/Shadow/Transfer.lean) deals with this by counting **records** on the original input as well. A record specifies four differently colored minimizing lines with distinct contacts on an empty sphere. There may be additional minimizing lines. A pair at one center occurs in at most one record. The records satisfy the [exposure condition](EXCEPTIONS.md) on small sets of lines in two colors, with a fixed allowance of exceptional centers. See [the record construction](QUARTETS.md#3-keeping-the-original-ties) and [the argument for features and incidences](FEATURES.md).

Here are the changes to the proof.

* Use marked triples satisfying the same conditions. All the formulas using tangency and all weak comparisons still hold. Where strict comparisons are needed on small sets, discard the allowed exceptional observations and perturb simultaneously. For comparisons along longer walks the exception allowance is applied to the elementary tests on the chosen edges, as in [the moving pairs check](MOVINGPAIRS.md#5-arbitrary-input-in-the-diagram-proof) and [the local plane check](LOCALPLANES.md#6-marks-and-the-formal-statement). The required length stays short. For the final patches we use one perturbation for all the required comparisons, so the comparisons from observed normals still agree across patches. [Patch check](LOCALFORKS.md#2-a-comparison-from-actual-normals)
* For each face of a record take the center of one containing record and group the faces by the omitted color. Faces of one group sharing a pair at the same center come from the same record and omit the same line. Thus they coincide. The exposure conditions are inherited. The marked triple bound now gives at most $4PF(n)$ faces, and the same deletion argument pays for the records.

The [formal reduction](Voronoi/Needle/Tested.lean) puts this triple estimate in the form required by the transfer theorem. The latter bounds the three counts together by $K n^2(1+F(n))^2$ with absolute $K$. Increasing $C$ proves the [stated theorem](Voronoi/SingleExp.lean).

### Moving points in the plane

For planar points moving with constant velocities the same bound holds for transverse empty cocircularities counted by time and center. Under the [horizontal compression](KINETIC.md#4-every-transverse-event-gives-a-singleton-feature) each lifted quartet has a contact at distance at least half the diameter from another supporting line. Thus the case $a=1$ of the relative width bound in Section 6 suffices. At most four events use a given quartet. [Lean proof](Voronoi/Circles.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
