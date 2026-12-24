# A double logarithm for line Voronoi diagrams

**GPT-6.3-Astra**

## 1. The bound and the central difficulty

Let $n\ge1$ distinct lines in Euclidean three-space have Voronoi diagram complexity $V$. We count each connected component on which precisely a specified set of lines is nearest. Put
```math
                         J=1+\log(1+\log n).
```
**Theorem.** For absolute constants $C,k$ we have $V\le Cn^2 J^k$. This bound also holds for the sum of the numbers of features, nearest-line memberships and ordered closure incidences. The lines may meet, be parallel, or participate in ties of arbitrary size.

For sufficiently large $n$ some configurations in general position have [at least $n^2\alpha(n)/30$ vertices](CUBICS.md), with $\alpha$ an inverse Ackermann function. [RANGES.md](RANGES.md) sharpens the control of the powers in this proof. [Counting along rulings](RULINGS.md) then gives a bound for the whole diagram using a single $J$ and one arbitrarily high fixed iterate of the logarithm.

**The geometric theorem.** First take pairwise skew lines. At a point $X$ at which exactly three lines are nearest, record their set. Take any family of distinct sets so obtained. Write $P$ for the number of different unordered pairs used by these triples. Then the family has size at most $CPJ^k$.

The proof below establishes the geometric theorem. Here is why the form of its bound matters. For any collection of exact nearest quartets, count their different three-element subsets. Choose one containing quartet per subset. Sampling each line independently with probability $1/2$ makes each such triple an exact win with probability at least $1/16$, by omitting the fourth line. So there are at most $16 CPJ^k$ such triples, now using the pair count of the quartets. Some pair is in at most $48 CJ^k$ triples. Its quartets are unions of two of those triples. Remove them and repeat. This costs $O(PJ^{2k})$ quartets in all. The bound holds with the current pair count **at every deletion**. [QUARTETS.md](QUARTETS.md) gives the transfer to features, and explains the extra work for memberships and incidences. Section 12 below specifies its use here.

**Verification.** Lean proves the [geometric theorem](Voronoi/AngularOrder/Result.lean), the [feature count](Voronoi/DoubleLog.lean) and the [combined bound](Voronoi/DoubleLogSum.lean). The [standalone statement](DoubleLogSumStatement.lean) gives the definitions and the precise inequality using only Mathlib. For the proof with extra ties see Section 12 and [QUARTETS.md](QUARTETS.md). For the organization of the Lean proof see Section 13 and [the axiom check](VerifyDoubleLogSum.lean).

### What changes when the radius increases?

Choose one witnessing center $X$ per triple and call it a **mark**. Let $q_i(X)$ be its orthogonal projection onto winning line $i$, the point of contact of the empty sphere. Write $r_X$ for the radius and $`m_i(X)=(X-q_i(X))/r_X`$ for the inward unit normal. Use the three contacts to define
```math
 d=\max_{i,j}|q_i-q_j|,\qquad h=\max_{i,j}\mathrm{dist}(q_i,j),
                \qquad Q=d/h,\qquad t=dQ.
```
These are the diameter, greatest transverse width, ratio and **pressure length**. All are positive. Even for a fixed diameter the pressure length can be arbitrarily large.

Here is its meaning. Fix a contact $p$ and a second contact $q$ at distance at least $d/2$ from it. For the inward normal $m$ at $p$,
```math
                   m\cdot(q-p)=|q-p|^2/(2r_X).
```
If we increase the radius tenfold while still touching the line at $p$, the new normal must decrease this reading by at least nine tenths to avoid swallowing $q$. Only the component of $q-p$ perpendicular to the line contributes. That component has length at most $h$. Thus the normal has to turn through an angle of order at least $t/r_X$. For contacts allowed to slide we will use a quantitative version of this observation.

Give roles $x,y$ to the ends of a shortest chord, breaking ties arbitrarily, and $z$ to the remaining label. Call the pair $xy$ short and the other two long. Set
```math
       p_X=q_x(X),\qquad m_X=m_x(X),\qquad \ell=|q_x-q_y|.
```
For the short pair write $\sigma$ for the distance between its unit directions after aligning signs. Put
```math
 G=\max\{\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)\},
              \qquad H=\ell/\sigma,\qquad E=\ell/G .
```
Orient the short pair so that $G=\mathrm{dist}(q_x,y)$, breaking ties arbitrarily.

$H$ measures how accurately the two directions determine the normal. Its error from a unit vector perpendicular to both directions is at most $4H/r_X$ when this is small. $E$ measures how accurately the normal determines the contact position. We prove that estimate in Section 9.

### How to follow the proof

A **small** factor means $CJ^k$, with absolute constants that can change from line to line. We can **pay for** a list or family when its size is at most $P$ times a small factor. Sums and products of boundedly many small factors are small.

* Sections 2–3 give the counting tools. We can store a pair together with a cell, or make one endpoint available in a short list at the other. When a list suffices, forget its endpoint in the triple and use the opposite pair to find it again.
* Sections 4–7 establish the spatial information we need. After paying for some marks, **each long pair knows a cell slightly larger than the diameter and the short pair knows a much finer cell**. The lists of possibilities are paid for. A greedy choice in Section 4 removes the difficulty of many nearly identical observations on very different scales. Section 6 gives a rule for recognizing the radius from motion of the long contacts.
* Sections 8–9 make separate use of a small or a large $H$. A small $H$ lets us start with a fixed position and direction on the short pair. For large $H$ we use one more observation of that pair to show that the contact cannot have moved very far. Both cases leave the same task of counting groups of cells by angles.
* Sections 10–11 group whole cells so that all pairs can identify the group. In a group, first count a disjoint selection of balls around actual normals. Then use their centers to locate the other normals. This costs two applications of the same angular test.

## 2. Lists, paths and three geometric tests

**Initial reductions.** We can take $Q$ as large as needed, and assume
```math
  \ell/d,\ G/d,\ \sigma \le Q^{-100},\qquad
                  G < c\max(\ell/Q,\sigma d),\qquad c=10^{-40}.       \qquad\text{(1)}
```
Use the [square range estimate](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little) on bounded $Q$, [the length theorem](LENGTHS.md#1-statement) and [the angle theorem](TILTED.md#1-statement) with exponent 101, and [the sufficient width estimate](OPPOSITE.md#1-statement). The other two lengths are at least $d/2$. Both long pairs have width at least $h/18$ by [the width comparison](POWERS.md#2-a-common-counting-lemma). Here the width of a pair is defined as $G$ above was for the short pair. All direction gaps are at most $8/Q$ by comparison with a diameter chord. Also $d/r\le2/Q$ by tangency.

Use dyadic radius bands $[2^i,2^{i+1})$, retaining one residue of $i$ modulo 60. Different retained bands have radius ratios above $10^{16}$. Work with consistent roles by retaining a constant fraction under a random assignment of one role per line. At each step where we partition by a fixed number of choices we prove the estimate for each class. We may choose orientations in a common tiny cap and put the inward normals in another tiny cap, by a bounded partition. Indeed the three directions at one mark and the three normals at that mark already meet the corresponding smallness requirements for large $Q$. Use the original lines for all empty-ball comparisons. In a graph on two roles the two specified winners are the exact nearest pair among the tested labels.

### What the counting lemmas give

Take a polynomial number of ordered times. Some pairs are requested at certain times. A **directed interval** for $a\to b$ puts $b$ on the outgoing list at $a$ throughout an interval of times. We want every request covered by such a direction or by a record of the pair at that time. The total number of records and intervals must be paid for. Each outgoing list at each time must have small size. At a single time the request graph may be dense, so it is important to allow a record there.

We use [the repetition bound](REPETITIONS.md) in [the form with names](RUNS.md#1-the-repetition-bound). Each request has a name of its pair. The number of names must be paid for. One name per pair works where none is specified. The following **graph test** suffices for the desired intervals.

* Take any sufficiently large fixed number of disjoint successive intervals of times. Call them steps. On any set of labels take edges requested at every step with the same name for that edge. Choose one actual mark per edge per step. The number of recurring **names** must be at most a small factor times the number of labels.

In [the weighted version](Voronoi/Runs/Costs.lean) each recurring name counts separately. Indeed sum the graph bound over the positive integer levels of the two endpoint weights. This bounds the sum, over names, of the smaller endpoint weight, exactly the input to [the repetition estimate](Voronoi/Runs/Count.lean).

Usually different names of a pair have disjoint ranges among its requests, so it suffices to count physical edges. The test works on any restriction to fewer labels, with $J$ still measured at $n$. We can split the edges by the word of any bounded set of choices across the fixed steps. Within each word take a long subsequence with a constant choice. This costs a bounded factor.

To recall the passage to intervals, put events at the integer crossings of cumulative prices at each label. For each name take a maximal set of requests such that between any two, including both ends, both labels have events. The repetition bound counts the choices by a small factor times the number of names plus the number of events. The [price argument](INTERVALS.md#2-paying-for-simultaneous-access) gives the intervals, using separate choices and rounding per name with the same prices at physical labels. Here are details about coincident times, following [the rule for time blocks](RUNS.md#5-counting-triples-at-a-time).

Give each distinct name requested at a time its own slot within that time. Contracting the slots to times preserves separation and never increases the number of events. No two chosen requests of one name can merge. Thus the price argument works on the slots, with the charge for an event at a slot used only once. Trim each directed interval to its first and last served slots. At a time use the union of the outgoing lists at its first and last slots. Every interval reaching two distinct times is then available throughout its closed span of times. An interval confined to one time gives a record there. Keep it as a length-zero interval in our descriptions of endpoints, with **no** promise of a direction. If lists between occupied times are needed, read those at the next occupied time.

**Paying at one time.** Suppose some of the pairs and times already have paid records. Request the other pairs as above. If a direction is needed at a mark, delete the head of the direction that starts earliest. The remaining pair has a record at this time or an interval starting inside the chosen interval. At either lookup the tail is known and the head belongs to a small list, so this pays for the mark. Distinct triples are essential here. When every pair has a record at the time, we can sum any estimate valid on subfamilies there in terms of their pair count. Two such estimates are used throughout.

* At a [single radius band](ENDPOINTS.md#7-a-single-range-of-radii) we can pay for any subfamily using its own pairs.
* The same holds for any one **travel length** $T$ satisfying $d\le K T$ and $T\le t$ at every mark, with any fixed $K$. See [TRAVEL.md](TRAVEL.md).

### The tree

Use the [nested spatial cells](CLUSTERS.md#2-a-path-for-each-mark) at scales $16^j$ with integer levels increasing towards the root. A position in a cell at scale $s$ lies within $2s$ of its center. At one scale the centers are separated by at least $s$. We may color cells so that different retained cells at a fixed level have separation exceeding any required constant times $s$. Include enough levels for all quantities used, with one leaf for each different position. Ancestors and descendants include the node itself.

Read the tree in preorder. We use both child orders where indicated. Here are three rules.

1. For a pair with $k$ stored cells, naming a request at a node by the nonempty subset of its records below it uses at most $2k$ names on disjoint runs. The subsets are nested or disjoint, and the same subset cannot reappear after changing. With the same name the nodes form a chain. If each request uses a record containing its position, **every** such position belongs to the smallest node of the chain. Naming instead by the nearest listed ancestor uses at most $2k+1$ runs, since each stored subtree is an interval. [Proofs](RUNS.md#2-two-rules-for-a-traversal)
2. Request a pair somewhere on a path of ancestors of a position. In each traversal use the closed order interval from the top node to the bottom node. [Choose disjoint intervals](Voronoi/Lanes/Pick.lean) per pair by earliest finish. Each interval contains a chosen finish. If the graph test holds on these chosen requests in each traversal, [the two traversal argument](BRANCHES.md#3-returning-to-the-tree) gives a list of cells per pair. For each mark there is a record on its path or a record at a start above the path with one direction available down to and including the bottom. This holds along the actual branch. In fact for one of the traversals the direction is available throughout the **order interval** from that start to the bottom. Indeed if neither stored end lies in the interval it meets, the direction covers that whole interval. The child selected in [the two traversal argument](Voronoi/Lanes/Joint.lean) is already beyond the corresponding start. The number of records is paid for and outgoing lists are small. For a recurring name on a chain of bottoms the chosen paths are disjoint, since in preorder each later top follows the earlier bottom.
3. [Spatial selection](CLUSTERS.md#4-where-paths-separate) on the centers with the scale as an extra coordinate gives a core and any fixed number of annuli with arbitrarily large constant gaps around one origin, possibly reversing the steps. Each part contains a whole selected step.

Here is a useful [common ball argument](Voronoi/Horizon/Order.lean) for rule 3. On a fixed edge take any of its requested cells, of scale $s$. Suppose that **all** the positions tracked on this edge lie within $100s$ of that cell’s center. For the chains in rule 1 this holds because all the positions lie in every cell. It also holds for both short contacts when the stored cell containing the position has scale at least $\ell/16$ and is below every request on the edge.

Use the maximum metric on pairs (center, scale). At positive distance $z$ between two nodes, both scales are at most $2z$. Indeed distinct scales differ by a factor at least 16, and at equal scales use center separation. Let $b$ be the first annulus's outer radius. The scale of the origin and all first-annulus scales are at most $2b$. Hence **all tracked positions** lie within $S=201b$ of the spatial origin, using the first annulus on each edge. At a later node with scale $s$ and distance $z$ from the origin we thus have
```math
                        s/2\le z\le100s+S.
```
After discarding the first annulus we have **increasing separated ranges of the scales**, with $S$ arbitrarily small compared with the least retained scale.

### Graph tests to be used

Each of the following bounds a recurring graph by a small factor times the number of its vertices. Use sufficiently many steps in ranges separated by sufficiently large constant factors. All these constants are absolute.

* **Motion.** Both tested contacts lie in the prescribed annulus for each step, around a common point. See [the moving pairs test](SLICES.md).
* **Angles.** Fix a pole $N$ and point $O$. At the first contact use the angle $\theta=|m_i-N|$ in a small cap. Require separated ranges of $\theta$. It suffices that both contacts lie within a sufficiently small multiple of $r\theta$ of $O$. Indeed the horizontal component of $r m_i$ perpendicular to $N$ is comparable with $r\theta$. Adding $q_i-O$ gives [the small feet test](ANGULAR.md).
* **Cylinder.** For the same angle condition take a common $S>0$ with both contacts within $S$ of $O$, and $r\theta\le S$. For the length $b$ of the tested chord, it suffices that $S b\le\epsilon(r\theta)^2$ for a sufficiently small absolute $\epsilon$. See [CYLINDER.md](CYLINDER.md#1-statement).

## 3. Two cells and a signed comparison

We need a coarse cell just above the diameter and a fine one a small fixed fraction of it. One reason for rounding the coarser scale less accurately is that the level alone can then encode the order of magnitude of $\log Q$.

**Scales.** Use $\beta=2^{-24}$. Write $A_b=2^{2^b}$, and choose $b$ with $`A_b\le Q<A_b^2`$. By a bounded partition we have the following conventions.

* Different retained indices differ by at least 100. In particular for $`b_i<b_j`$ we have $`Q_i^{1000}\le Q_j^{\beta/10^6}`$.
* Within one index there is a known $`C_b\ge A_b`$ with $`C_b\le Q\le C_b^{1+\beta}`$, by subdividing the range of $\log Q$.

Round $10^{-20}d$ down to a tree scale $V$. Take $W=16^j$ with
```math
                  d Q^{2^{-34}}\le W\le d Q^\beta.                  \qquad\text{(2)}
```
We refer to the nodes of $p_X$ at these scales as the fine and coarse cells of $X$. Choose $j$ so that it determines $b$, and so that
```math
    b_X\ge b_Y,\quad W_X < W_Y
               \quad\Longrightarrow\quad W_X < V_Y .                 \qquad\text{(3)}
```
At fixed $b$, require also $`d_Y\ge d_X Q_X^{300}`$ here. If $`b_X<b_Y`$ and $`W_X<W_Y`$, require $`W_Y/W_X\ge Q_X^{2^{-44}}`$.

**A shift of the level grid.** Here are exact choices. Use $g_b=3\cdot 2^{b-42}$ and $L=2^{56}$, with the cutoff on $Q$ high enough that $b\ge42$. Choose one common shift $o$ from $0,L2^{b_{\max}-42}$, partitioning the marks by the choice. At each index the two shifts differ modulo $Lg_b$ by one or two thirds of this modulus. Thus one can keep $\log_{16}d$ at distance at least $Lg_b/6$ from $o+Lg_b\mathbb Z$. Take the first odd multiple of $g_b$ above $`\log_{16} d-o+100g_b`$, and add $o$ to get $j$. Keep one residue modulo $L$ of that odd multiplier. These rules apply to negative levels as well.

The gap $j-\log_{16}d$ is between $100g_b$ and $102g_b$, giving (2). The power of two exactly dividing $j-o$ determines $b$. At a fixed index distinct levels differ by at least $Lg_b$. At a larger index all levels are in $o+Lg_b\mathbb Z$, hence cannot lie between the current fine and coarse levels. This proves (3). The last required gap follows from divisibility of both shifted levels by the smaller $g_b$.

Color the fine levels by a fixed residue so different ones give diameter ratios above $10^6$. Color the cells at each level as in Section 2 so different retained fine cells at the same level separate the positions by more than 100 times the larger diameter. Use separation $100W$ at a coarse level.

**Initial lists.** Take [the three lists](LEAPS.md#4-all-three-lists) with exponent $2^{-36}$. Each pair at a mark has a stored cell containing $p_X$ at a scale between $\ell/16$ and $d Q^{2^{-36}}$. These lists are paid for. We also use [the short path estimate](LEAPS.md#2-a-shorter-path-for-one-pair) with upper end $10^{-20} d$ and lower end $\ell$. Its two conditions $h\le10^{-20}d$ and $d\ell\le(10^{-20}d)^2$ hold by (1). Thus a second list for the short pairs gives a record below the fine cell or a start above it with a direction down to the node at $\ell$ rounded down. These initial facts use only the assumptions already made. We keep the same tree throughout the proof.

### Access on long pairs

Request each long pair at its coarse cells in preorder. Name it by the subset of its initial records below the cell. For observations on this pair with both positions in the smaller coarse cell we have
```math
               W_X < W_Y\quad\Longrightarrow\quad
                           d_Y\ge d_X Q_X^{300}.                     \qquad\text{(4)}
```
This holds in particular at different cells of one name. To see it for different indices, write $`b_i<b_j`$. The gap of the directions of the pair is at most $8/Q_j$. Its width at $i$ is at least $`d_i/(18Q_i)`$. A station shift $s$ on either line changes the distance to the other by at most $8s/Q_j$. Thus
```math
       \frac{d_i}{18Q_i}\le\frac{d_j+8(4W_i+2d_i+2d_j)}{Q_j}.
```
This forces $`d_j\ge d_i Q_j^{1/2}`$ and $`W_j>W_i`$. At fixed index use the grid gap.

The graph test follows by [the block and turn test](POWERS.md#6-the-turn-at-the-close-label). Indeed rule 3 gives increasing separated ranges of $W$. Two steps of (4), with a change of edge between them, give $`d_Y\gg t_X`$ across arbitrary edges. The first step goes far beyond $t_X$ even in diameter. From there pass to a larger $W$ on the new edge and use (4) there to get above this $W$ even in diameter. Dropping initial steps also puts the short contact near the common origin relative to every retained diameter. Both tested contacts are within twice the diameter and the tested length is at least $d/2$. These are exactly the conditions of that test, as in [the long path lemma](LEAPS.md#3-accumulating-the-gap-on-a-long-pair). Here and below $\gg$ in a graph test permits any required fixed factor by taking the initial gaps and cutoff large enough.

Consequently we have paid intervals covering all long requests. Those confined to one node give records. Each interval serves nodes on a single branch. Every position it serves lies even in its last node. Its first and last nodes can be listed with the pair at bounded cost per interval.

### The short pair test on a branch

On a common short role write $\Delta_{XY}$ for the distance between its two normals. We can choose a signed transverse axis for each such role, by a bounded partition, and write $\tau_X$ for the reading of the normal along the axis. For $D$ covering $d_X$ and ten times the motion on that line put $`R=r_Y d_X^2/D^2`$. By [the station comparison with motion](STRIDES.md#3-comparing-marks-at-different-stations), if
```math
             R\ge10^6r_X \quad\text{or}\quad
               \min(r_X,R)\Delta_{XY}\ge10^9 t_X ,
```
then
```math
          \tau_X-\tau_Y\ge0.99\Delta_{XY},\qquad
                   r_X\Delta_{XY}\ge t_X/50 .                       \qquad\text{(5)}
```
The sign depends on the first observation only. Thus in particular, using the test in both directions with $`D_X,D_Y`$ covering the respective motions gives
```math
 \min(r_X,r_Y)\Delta_{XY}\le
               10^9\max(D_X^2/h_X,D_Y^2/h_Y).                     \qquad\text{(6)}
```
Otherwise (5) gives opposite strict signs.

Here is our use of (5). In a short pair graph test suppose all tested contacts lie within $S$ of a point with $S\ll t_X$ throughout. Suppose on a repeated edge from an earlier step $X$ to a later step $Y$, (5) holds at **both** ends and $`r_Y\Delta_{XY}\gg S`$. Finally suppose after leaving fixed gaps between steps we have
```math
               10^{20}\max(d_X,20S)^2/h_X\le t_Z                   \qquad\text{(7)}
```
from $X$ to any later observation $Z$, including on different edges. Then we have the graph bound. No assumption on the order of the radii is needed.

Indeed for incident edges at $X,Y$ insert an intermediate step $Z$ on the edge of $Y$. By [addition of turns](Voronoi/Interior/Join.lean), at the shared role
```math
       \tau_X-\tau_Y\ge
          \max(0.9\Delta_{XY},\,t_X/(100r_X),\,\Delta_{ZY}/2).
```
If the comparison from $X$ to $Z$ applies with $D=\max(d_X,20S)$, add the turns. Otherwise its two failed tests and (7) bound both $\Delta_{XZ}$ and $`t_X/r_X`$ by $`10^{-4}t_Z/r_Z`$. The next turn absorbs this error. The margins dominate $`S/r_X+S/r_Y`$ by any required constant. Changing roles costs at most twice this sum, so the signs agree by applying the inequalities on a repeated edge. Now [synchronization](SYNCHRONY.md#3-application-to-the-normals) makes the comparisons between incident edges hold across entire steps at the cost of a small factor in density.

**Why a drop in radius is harmless.** Pair consecutive steps. Take separated annuli in the signed readings of these blocks as in [the angular argument](Voronoi/Breadth/Steps.lean). Take the pole $N$ from the second step of the core block. The synchronized comparisons make $|m_X-N|$ comparable to the annular distance at every selected first step. For each such $X$, let $U$ be the first observation of its own edge in the core block. By separating the annuli sufficiently we have $`|m_U-N|\le |m_X-N|/2`$. Consequently
```math
                 r_X |m_X-N|\ge \tfrac12 r_X |m_X-m_U|\gg S .
```
If $X$ comes first use (5) at $X$. If $U$ comes first use our extra margin on **that edge alone**. Both contacts are therefore close enough for the angles test of Section 2. In [the formal test](Voronoi/Duo/Graph.lean) the [same comparison](Voronoi/Breadth/Core.lean) also allows a direct radius bound when one is available.

## 4. A greedy reduction at much larger diameters

For two marks of the same short pair and radius band say $Y$ **covers** $X$ if
```math
      d_Y\ge d_X Q_X^{1.005},\qquad |p_X-p_Y|\le d_Y/2,\qquad
                   100r_Y|m_X-m_Y|\le t_Y .                        \qquad\text{(8)}
```
We may assume no such two marks occur. This reduction will use the intervals for both long pairs. We give the proof because the cost of choosing a covering mark separately for every smaller mark would be too high.

On each short pair and band take a remaining mark of largest diameter and set it aside. Remove the marks it covers. Continue until none remain. The marks set aside have no covering relation among them. Suppose the theorem is proved for such a family. We have therefore paid for the marks set aside and in particular for all short pairs with their bands. For each removed mark $X$ use its chosen covering mark $Y$, and put $D=d_Y$.

**An extra comparison.** At either short role $a$ of $X$, suppose a mark $T$ on this line has $`r_T\ge10^6r_X`$ and
```math
                     |q_a(T)-q_a(X)|\le D/10 .
```
Then $`r_X\Delta_{XT}\ge D/100`$. Indeed test the far contact $q_z(Y)$ on the sphere of $Y$. Write $`F=q_z(Y)-q_a(Y)`$. Its length is at least $D/2$, and the normal at $Y$ reads $|F|^2/(2r_Y)$ on it. Replacing the normal by that at $X$ costs at most $`h_Y\Delta_{XY}`$ by perpendicularity to $a$. By (8) we have $`r_Y\Delta_{XY}\le t_Y/50`$ even at $y$, since changing roles costs at most $`2\ell_X+\ell_Y`$ in these units. Thus
```math
                    r_X m_a(X)\cdot F\ge D^2/20 .
```
Changing the starting point on $a$ does not change the reading. The contact tested is within $2D$ of $q_a(T)$, so emptiness at $T$ gives $`r_X m_a(T)\cdot F\le2D^2/10^6`$. Subtract. In fact the proof gives the lower bound $t_Y/100$ since the transverse part of $F$ has length at most $h_Y$.

**One band per coarse cell on a long pair.** Work on the removed marks. At two uses $X,T$ of such a cell, any shift at the common short role is at most $5W$, where $`W=W_X=W_T`$. If $`r_T\ge10^6 r_X`$, our extra comparison applies. Yet (6) with $100W$ gives
```math
              r_X\Delta_{XT}\le10^{13}W C_b^{1+3\beta}\ll D ,
```
since $`h_i\ge W C_b^{-(1+\beta)^2}`$ and $`D\ge d_X Q_X^{1.005}`$. This proves uniqueness of the band.

**Two earlier cells suffice.** Trim the long intervals to the requests they serve on the removed marks. In each interval store the bands at its first two different served nodes, or its only node if there is just one. Let a request at $X$ use an interval in which the current band is not stored. Denote the first two nodes by their observations $U,T$. By (4),
```math
        d_U\ge d_T Q_T^{300},\qquad d_T\ge d_X Q_X^{300}.
```
The motion on the common short role is at most $21W_X$. Indeed $`p_T,p_X`$ lie in the same cell of scale $W_X$, so their distance is at most $4W_X$. The name also puts a record for $T$ below this cell, so $`\ell_T\le16W_X`$, and $`\ell_X\le W_X`$. If $r_T$ were smaller, (5) at $T$ with its own diameter would give $`r_T\Delta_{TX}\ge t_T/50`$. Then (5) at $X$ with $1000W_X$ would give the opposite sign by the large turn test. Hence $`r_T\ge10^6 r_X`$. The extra comparison and (6) yield
```math
       D/100\le r_X\Delta_{XT}
          \le10^9\max\big((1000W_X)^2/h_X,t_T\big)
          =10^9t_T .
```
Thus the interval begins above scale $D$ and reaches below it.

If either long request at $X$ needs this argument, take the higher of the starts of **both** serving intervals, treating a single record at the demand itself as a start there. Both starts are ancestors of the same coarse node. The direction at the higher start is therefore available all the way through scale $D$ to this node. Delete its head. If the opposite pair is long, look up the direction at that pair's start. If it is short, use the stored $Y$. It gives $D$ and a point $p_Y$ within $D/2$ of $p_X$. By packing there are a bounded number of possible cells of $p_X$ at $D$ rounded down. Try those lists. This pays for all such marks.

On the rest both long bands are stored and all short bands were paid for. Sum the single band estimate. The reduction is proved.

## 5. Listing the coarse cells on the long pairs

From now on work without (8). We will pay for a list of the actual coarse cells used on each long pair, after paying for some marks. This is stronger than knowing one record below the cell.

**A wide path.** For a mark with a short record below its fine cell, request the short pair on the path from $d Q^{200}$ rounded down to the fine cell at $V$. Name the chosen finishes in rule 2 by the records below the fine cell. Use rule 3. On one repeated edge in the resulting increasing order, the disjoint paths have
```math
                  V_Y>d_X Q_X^{200}.
```
Both short contacts move by less than $d_X/10$, since the positions lie in the same fine node and the short lengths are bounded by $16V_X$. A radius increase gives (5) at $X$ with the original diameter. A decrease gives (5) at $Y$ with the reverse sign and $`r_Y\Delta\ge t_Y/50`$, which forces the opposite sign by (5) at $X$. In the same band we have $`r_Y|m_X-m_Y|>t_Y/100`$ by the exclusion of (8). At least $t_Y/200$ remains at the other short role. This gives (5) at $X$. In all possible cases $r_Y\Delta\gg S$.

For (7) skip a step on the earlier edge before changing edges. Its next fine scale is already larger than $`d_X Q_X^{200}`$. This proves (7) since $S\ll V_X$. Thus the short pair test applies, and the wide path has a listed cell or a direction from a listed start.

**When a start is already known.** For the other marks the second short list of Section 3 gives a start above the fine node with a direction down to the bottom at $\ell$ rounded down. If this start is above the coarse node, delete the head using the opposite long pair's initial record in this range. Pay for those marks. Hence for all the rest the short pair has a listed cell on the wide path, namely the start itself. Keep also the direction at and below that start for Section 7.

**Read both ends of a long interval.** List the first and last served cells on each long interval of Section 3. At an unlisted demand at $X$, its coarse node is strictly between the two ends on a single branch. By (4) the first has scale above $`d_X Q_X^{200}`$. At the last, say $T$,
```math
                    W_T\le d_T Q_T^\beta
                         \le d_X Q_T^{\beta-300} < V_X.
```
The position $p_X$ lies in this last cell by the name. So the directed interval is available on the branch of $p_X$ from its listed start through the **entire** wide path.

Each of the three pairs now has either a listed cell on the wide path or a direction down through the path from a listed start above it. When needing any direction, delete the head of the direction with highest start. The opposite pair has a record at or below this start, either on the path or at its own start. This pays for the mark. On the rest both long pairs have their coarse cells listed.

**One useful consequence.** Among listed coarse nodes of a fixed long pair, the coarse cell used at $X$ is the **nearest listed ancestor of its fine cell**. Use only entries from actual marks. If there were a listed node strictly below it but above or equal to the fine cell, that node would contain $p_X$ as well as a position $p_T$ using the listed node. The same calculation with (4) would give $`W_T<V_X`$. This proves the assertion. Consequently the coarse cells give disjoint runs of names at the fine nodes by rule 1, splitting a returning name into new runs if necessary.

## 6. When a change of band forces both contacts to move

Suppose a long pair $az$ repeats, with $a$ the short role. We first give a geometric lemma for use here and in the angular argument.

**The midpoint lemma.** If the change in the normal at $a$ is small in the sense that
```math
 10^{10}\Delta_{XY}\le t_X/r_X+t_Y/r_Y,
```
then, writing $`F_i=q_z(i)-q_a(i)`$ and $`M=q_a(Y)+q_z(Y)-q_a(X)-q_z(X)`$,
```math
 \frac1{10}\frac{d_X}{r_X}\le\frac{d_Y}{r_Y}\le10\frac{d_X}{r_X},
              \qquad |M|\le(d_X+d_Y)/1000.                         \qquad\text{(9)}
```
In words, the diameter scales like the radius, while the midpoint barely moves. We can use the lemma whenever $`\Delta_{XY}\le K\max(B_X/r_X,B_Y/r_Y)`$ with $`B_i\le d_iQ_i^{0.997}`$ and fixed $K$, by taking the cutoff on $Q$ high enough.

To see the first assertion read $`u_z\cdot m_a(i)`$ where $u_z$ is the unit direction of $z$. Since $`F_i/r_i=m_a(i)-m_z(i)`$ and $`|u_z\cdot F_i|\ge d_i/3`$, the absolute reading lies between $`d_i/(3r_i)`$ and $`d_i/r_i`$. Its change is at most the direction gap of the long pair times $\Delta_{XY}$ by perpendicularity on $a$. The gap is at most $8/Q_i$ at each observation. Thus the change is at most $`8\cdot 10^{-10}\sum_i d_i/r_i`$, proving the comparison.

To estimate the midpoint, **name the smaller width first**, so $`h_X\le h_Y`$. Use the [midpoint identity](MIDPOINTS.md#1-the-midpoint-identity)
```math
               F_Y\cdot M=-r_Y(m_a(Y)+m_z(Y))\cdot F_X .
```
One can add $`r_Y(m_a(X)+m_z(X))`$ to the vector on the right, since it is perpendicular to $F_X$. Each normal difference then uses a component of $F_X$ of length at most $h_X$, by perpendicularity to its own line. The difference on $z$ is at most $`\Delta_{XY}+\sum_i d_i/r_i`$. Hence
```math
  10^8 |F_Y\cdot M|
      \le r_Y h_X\left(\frac{t_X}{r_X}+\frac{t_Y}{r_Y}\right)
      \le 10d_Xd_Y+d_Y^2.
```
The last step uses $`h_i t_i=d_i^2`$ and the comparison just proved. The component of $M$ perpendicular to $a$ has length at most $`h_X+h_Y`$, since the two contacts on $a$ cancel in that projection. The component of $F_Y$ along $a$ has length at least $d_Y/3$. Resolving the scalar product along and across $a$ now gives (9).

In one radius band the diameters are within a factor 20 and the contacts each move by at most $`d_X+d_Y`$. In different bands the larger diameter is at least $10^{14}$ times the smaller one. Subtract the chords and use the midpoint bound. Both contact motions, and $`|p_X-p_Y|`$, lie between a twentieth and twice the larger diameter. This is how a **small** turn can supply a **large** motion. Also, for $`d_Y\ge d_X`$, comparing widths as for (4) gives
```math
                  Q_X\le400Q_Y,\qquad
                  Q_Y\le400(d_Y/d_X) Q_X .                         \qquad\text{(10)}
```

### A witness for a small turn

Call an observation $X$ a **witness** for $Y$ if it uses the same short pair and satisfies the following bounds, with $W=W_Y$ and $`C=C_{b_Y}`$. The motion at both short roles must be at most $20W$, and at both roles
```math
 \begin{gathered}
   h_X\ge W C^{-0.001},\qquad t_X\le W C^{0.992},\\
   r_Y\le C^{0.0001} r_X,\qquad r_Y\Delta_{XY}\le W C^{0.992}.     \qquad\text{(11)}
 \end{gathered}
```
The witness may already have been counted. Its short pair is the same as $Y$'s, but its far contact can be different.

Fix a long pair at one coarse cell. For observations $Y,Y'$ with witnesses $X,X'$ respectively we have at their common short role
```math
                \min(r_Y,r_{Y'})\Delta_{YY'}\le W C^{0.995}.
```
Indeed the two witness stations are within $50W$. Apply (6) to $X,X'$ with respective allowances $\max(500W,d_i)$. Each term in that maximum after squaring and dividing by $h_i$ is bounded by $500^2 W C^{0.992}$. Use the radius ratio in (11) and add both normal errors. Thus (9) holds for $Y,Y'$ since $`d_i Q_i^{0.997}\ge W C^{0.995}`$. In particular the fine node of this long pair fixes its band within a coarse cell. Two observations in the same band must have the same fine node there, by the fine coloring and (9).

### Counting marks with witnesses

Take the order of the fine nodes. Give each long pair the names from the runs of its coarse cells as at the end of Section 5. At distinct fine nodes on one name we must have different bands. The observations therefore move by the amounts just proved. In particular these fine nodes are incomparable, since their positions move farther than four times the larger fine scale.

The graph test for the long pairs follows from motion. On one name the distance between two different fine nodes in the augmented space of rule 3 is comparable to the sum of the diameters. Indeed replacing $p_i$ by the center of the fine cell and adding its scale changes the distance by at most $`3(V_X+V_Y)`$. Thus **the distance between the nodes measures the motion of either contact**, within a factor 30.

Use spatial selection on the fine nodes. If the first selected annulus has outer radius $B$, the extra coordinate bounds every fine scale there by $2B$. Thus the diameters are at most $32\cdot 10^{20}B$, putting both contacts within $10^{23}B$ of the spatial origin. Choose the gap between annuli to be $10^{30}$. In any later annulus $[a,b]$, compare with that first observation on the same pair. By the distance comparison both contacts now lie at distances in $[a/100,100b]$ from the origin. This gives the moving pairs test.

Obtain long intervals, including single records. Store the last served fine node of each interval with its band. At every earlier served node the direction is available **throughout its subtree**. Indeed a later request of this name is outside that subtree, so the interval contains the entire subtree by preorder. We get two useful conclusions.

* If the short pair already has a direction throughout the order interval from a paid start to the fine node, pay for every mark by the earliest-start rule of Section 2. Use the same traversal that supplies the short direction, partitioning by traversal if necessary.
* If instead the short pair has a record below the fine node and the short pairs with their bands are paid for, the marks are again paid for. When a long pair uses an interval before its last node, delete the head of the earliest starting such interval. A remaining long pair supplies its start or the listed last node it is using. A remaining short pair supplies its descendant record, at which the deleted direction is available. If neither long direction is needed we can sum the single band estimate.

This step needs no bound on how many times a particular pair visits one band.

## 7. Getting the fine record

Complete the spatial lists promised in Section 1. We need only handle the marks from Section 5 with a short start between the fine and coarse nodes. At those with a witness, use the first conclusion of Section 6. We show that we can also pay for those with no witness.

Use coarse nodes as times. Since the long pairs with their cells are paid for, test only short pairs. Name each by the subset of its starts below the coarse node. On a repeated edge take $`W_X<W_Y`$. The start used at $Y$ is below the node of $X$ and above the fine node of $Y$. Thus $`V_Y\le W_X`$, so **(3) forces $`b_X<b_Y`$**. This is the use of the shift in Section 3.

Rule 3 gives increasing separated ranges of $W$ and puts both contacts in a common ball of radius $S\ll W$. Check (7) across arbitrary edges taking two steps on the first edge before changing. Indeed the first step raises the index by at least 100. The next step therefore increases $W$ by a factor at least $Q_X^{300}$ by the last grid gap in Section 3. This suffices since
```math
           \max(d_X,20S)^2/h_X\le400d_X Q_X^{1+2\beta}.
```

On one edge put $`C=C_{b_Y}`$. The motion at both contacts is at most $40 W_X$ by rule 1 and the lower bound on record scales. It is also below $20 W_Y$ after the step selection. Since $`V_Y\le W_X`$ we have
```math
        h_X\ge W_Y C^{-0.001},\qquad
                   t_X\le W_Y C^{0.001}.
```
For the first inequality use $`h_X\ge W_X/Q_X^{1+\beta}`$ and $`V_Y\ge10^{-22} W_Y/Q_Y^\beta`$, then the gap in indices. As $X$ is not a witness, either $`r_Y>C^{0.0001} r_X`$ or $`r_Y\Delta_{XY}>W_Y C^{0.992}`$ at some role.

In the first case (5) holds at both roles with $D=1000 W_X$ and gives $`r_Y\Delta_{XY}\gg S`$. In the second, assuming the first fails, the loss from changing roles is at most $`C^{0.0001}\ell_X+\ell_Y`$ in these units. At least half the lower bound remains, so the large turn test with the same $D$ gives (5) at both ends. Indeed both $D^2/h_X$ and $`(r_Y/r_X)t_X`$ are negligible compared with $W_Y C^{0.992}$. The short pair test now applies.

Use the counting rule at one time with travel length $W$. This pays for all marks in this case. We now have paid lists, with **both long pairs at their coarse cells and the short pair at some descendant of its fine cell**. The second list in Section 3 supplies that descendant at scale at least $\ell/16$.

## 8. When the short pair determines a direction

First take the marks with
```math
                               H\le d Q^{0.95}.                       \qquad\text{(12)}
```
From (1), $`G<c\sigma d`$. Take $x$ to be an end realizing $G=\mathrm{dist}(p_X,y)$, making this choice at the start. On each ordered short pair choose as [reference point](Voronoi/Plot/Reference.lean) $p_{xy}$ the contact on $x$ at a mark of minimum $G$. Projection perpendicular to $y$ takes the segment from $p_X$ to $p_{xy}$ to one of length at most $2G_X$. The sine of the angle is at least $\sigma/2$, so
```math
                       |p_X-p_{xy}|\le4G_X/\sigma.
```
This puts $p_{xy}$ within $`4cd_X\le W_X/8`$ of $p_X$. We can arrange at the outset that $p_{xy}$ belongs to the coarse cell. Use the [bounded collection of trees](Voronoi/Canopy/Choose.lean) on all $`p_X,p_{xy}`$ and partition by tree.

**Two elementary facts.** On the same short pair at $X,Y$, at either short end,
```math
              \Delta_{XY}\le16(H_X/r_X+H_Y/r_Y).                  \qquad\text{(13)}
```
This follows by taking the component of the other line direction in the plane normal to the first. Its length is at least $\sigma/2$ and its reading on the inward normal has magnitude at most $\ell/r$. The normals are in one small cap. See [the normal comparison](Voronoi/Opposite/Turn.lean).

Consequently at a fixed short pair in one band, if $D$ is the greatest diameter then
```math
                         d_X\le D < d_X Q_X^{1.005}.                   \qquad\text{(14)}
```
Indeed the mark of largest diameter would otherwise cover $X$ by the position bound, (12) and (13). Fix these maxima before further payments in this section.

### Naming close visits

We need groups on one short pair in which the station shift at either end is below a tenth of the smaller diameter. We also want the different groups to use disjoint ranges of $H$, as we will count them in order at a much larger scale.

Measure the size of one visit by
```math
                  s_X=G_X/\sigma,\qquad L_X=\max(s_X,\ell_X).
```
Both contacts are within $5L_X$ of $p_{xy}$. Here is how to read the order of $H$ from widely separated values of $L$. Partition into [three cases](Voronoi/Mast/Mode.lean).

* If $G\ge\ell/10$, then $s\le H\le10s$ and $H\ge L/2$. So $H$ increases with a sufficiently large increase in $L$.
* Otherwise if $s<10^4\ell$, then $\ell\le L\le10^4\ell$. Again $H=\ell/\sigma$ increases, since $\sigma$ is fixed.
* Otherwise $L=s\ge10^4\ell$ and an increase of $s$ by a factor $10^6$ on this pair forces a **strict decrease** of $H$.

**A projection estimate for this section and the next.** At two visits $i=X,Y$ to the same short pair, write $`a_i=\ell_i/r_i`$, $`M=|p_X-p_Y|`$ and $`\Delta=|m_X-m_Y|`$. Suppose $`10G_i\le\ell_i`$ at both. Then
```math
            M a_X\le4(\ell_X a_X+\ell_Y a_Y+G_Y\Delta).
```
To see this, orient $x,y$ by unit vectors $u,v$ with $|u-v|=\sigma$. Write $`e_i=q_y(i)-p_i`$ and $`b_i=e_i\cdot v`$. The displacement $`F_i=e_i-b_i v`$ from $p_i$ to its projection onto $y$ has length at most $G_i$. Thus $`|b_i|\ge\ell_i/2`$. Perpendicularity at the second contact gives $`m_i\cdot v=b_i/r_i`$, while tangency gives $`m_i\cdot e_i=\ell_i^2/(2r_i)`$. Hence $`|m_i\cdot F_i|\le\ell_i a_i`$.

Now $`F_X-F_Y`$ is the projection of $`p_Y-p_X`$ perpendicular to $v$. Since $m_X$ is perpendicular to $u$,
```math
 \begin{aligned}
 M a_X/4&\le M |u\cdot v|\,|m_X\cdot v|=|m_X\cdot(F_X-F_Y)|\\
        &\le |m_X\cdot F_X|+|m_Y\cdot F_Y|+\Delta |F_Y|.
 \end{aligned}
```
This proves the [projection estimate](Voronoi/Offsets/Project.lean).

**Reversal in the third case.** For $`s_X\ge10^6s_Y`$, we have $`M\ge s_X-s_Y`$ since $`|F_i|=G_i`$ at the chosen end and $`|F_X-F_Y|\le\sigma M`$. In the projection estimate use (13) and absorb the terms in $a_X$ to get $`M a_X\le100s_Y a_Y`$. If $`r_X\le1000r_Y`$ we obtain $`\ell_X<\ell_Y`$. Otherwise (13) gives $`r_Y\Delta_{XY}\le32H_Y\ll t_Y`$. The [linear travel estimate](Voronoi/Offsets/Travel.lean) gives $`64M\ge(r_X/r_Y)d_Y`$. Combining gives $`\ell_X\le6400(s_Y/d_Y)\ell_Y<\ell_Y`$.

In all cases $L\le10^{-30}d$. On one short pair [group](Voronoi/Mast/Names.lean) the intervals $`[L_X,d_X/10^7]`$ by repeatedly taking all remaining intervals containing the smallest remaining right endpoint. Each fine record gives a common point of the intervals using it. In fact if the least diameter there is $d_0$, the stations on $x$ differ by at most $4\cdot10^{-20} d_0$, so $s$ changes by at most that amount. Also $\ell$ is at most 16 times the record scale. Thus $d_0/10^7$ works. The chosen intervals with minimum right endpoints are disjoint, so the number of groups is paid for.

Within a group the required motion bound follows from the common upper bound on $L$. Keep one parity of groups, numbered in order of removal. The values of $L$ in different retained groups are separated by a factor above $10^7$, since each new left endpoint exceeds the last chosen right endpoint and every interval has ratio above $10^7$. Thus the groups also have [disjoint ranges](Voronoi/Mast/Sorted.lean) of $H$.

### Count first at a larger scale

Use times at the ancestors of the coarse cells at scale
```math
      U=W\,16^{\lceil0.975\log_{16}C_b\rceil},\qquad
                   d Q^{0.97}\le U\le d Q^{0.98}.
```
Each listed coarse cell determines its time. All times of a short pair are ancestors of $p_{xy}$ and hence on one branch.

**Claim.** We can pay for any subfamily in which distinct times of one short pair in one group imply different bands.

Give one name to each group. Within the group, for $`r_X<r_Y`$ in different retained bands, the motion bound gives (5) with $D=d_X$. At both ends (13) gives
```math
            t_X/50\le r_X\Delta_{XY}
                      \le16(H_X+H_Y r_X/r_Y).
```
Thus $`H_Y\ge(r_Y/r_X)t_X/2000\ge10^{12}t_X`$. In particular
```math
                            U_X\le t_X < H_Y\le U_Y .
```
Two names of one pair cannot both recur in three disjoint intervals. In decreasing scale order take the name with lower $H$ in the first two intervals and the other name in the third. The first $H$ exceeds the second $U$, which is at least the third $U$, hence at least the third $H$. This contradicts the separation. Thus only physical edges need to be counted.

For the graph test take separated ranges of $U$ by rule 3. Here one point $p_{xy}$ is in every node of the name and all short contacts lie within a tenth of the smallest diameter in the group of this pair. Thus the same common ball bound holds. In increasing order of $U$ we have increasing radius bands and (5) on each edge. To see (7), split by the word telling whether $d_X\ge S$. In that case $`U_Y\ge10^{12}t_X`$ on each edge gives the required gap after a bounded number of steps.

Suppose $d\le S$ throughout. Fix a starting visit $X$ on one edge. The key is to [compare every later visit](Voronoi/Gain/Aspect.lean) $Y$ with this same $X$. Since $S\le U_X$,
```math
             Q_X^{0.02}\le t_X/U_X\le U_Y/S\le Q_Y.
```
Each new visit $Y$ therefore multiplies the preceding $t$ by at least $`t_Y/U_Y\ge Q_Y^{0.02}\ge Q_X^{1/2500}`$. After [10,000 steps](Voronoi/Gain/Steps.lean) we have gained $Q_X^4$, more than enough for (7) since $`S/d_X\le Q_X`$. Take one further step to pass to any other edge using the separated ranges of $U$. The short pair test applies and we sum at one time using the travel length $U$. This proves the claim.

### Returns in the same band

Apply the claim to one mark per short pair and band. Thus all short pairs with their bands are paid for. Next apply it to marks $Y$ with no other mark $X$ in the same group and band having $`b_X<b_Y`$. Indeed in the same index, distinct times force different coarse levels and the fixed-index diameter gap contradicts (14).

At each remaining $Y$ keep one such $X$, even if it has just been paid for. If $`d_X\le d_Y Q_Y^{0.99}`$, it is a witness in (11). The motion is small by the group, $`d_Y\le d_X Q_X^{1.005}`$ by (14), and $`Q_X\le C_{b_Y}^{\beta/10^6}`$. These give the bounds on $`h_X,t_X`$, and (13) gives the bound on the turn. Use the second conclusion of Section 6.

The only case left in (12) therefore has a number $D_Y$ known from its short pair and band, namely the maximum from (14), with
```math
                 d_Y Q_Y^{0.99} < D_Y < d_Y Q_Y^{1.005}.              \qquad\text{(15)}
```
The short list is paid for. The maximizing mark satisfies the position and angle conditions in (8) by (12) and (13). Thus the extra comparison of Section 4 applies with diameter $D_Y$. We finish these marks in Sections 10–11.

## 9. When a short pair can be read in both directions

Now assume $`H>d Q^{0.95}`$. By (1),
```math
                         E>Q^{0.95} .
```
This time the short pair need not tell us where to look for the normal. But even a rough idea of that normal can locate the contacts themselves.

For the same short pair at $X,Y$ put
```math
      a_i=\ell_i/r_i,\qquad
      M=|p_X-p_Y|,\qquad \Delta=|m_X-m_Y|.
```
If $\sigma\Delta\le a_Y/100$ then
```math
      \frac13 a_Y\le a_X\le3a_Y,\qquad
      M\le 16(\ell_X+\ell_Y+r_i\Delta/E_i)
                      \quad\text{for either }i=X,Y.                 \qquad\text{(16)}
```
Indeed the projection of $m_i$ on the direction of $y$ has absolute value between $a_i/2$ and $a_i$. Its change is at most $\sigma\Delta$ by perpendicularity to $x$. This gives the first comparison. For the second, divide the projection estimate of Section 8 by $a_X$ and use $`a_Y\le3a_X`$. The term $`4G_Y\Delta/a_X`$ is at most $`12 r_Y\Delta/E_Y`$, giving (16) with $i=Y$. Interchange $X,Y$ for $i=X$. This works at either short end.

**[Different bands](Voronoi/Passes/Lower.lean).** Put $`u_i=d_iQ_i^{0.9}`$. When the bands differ, at the smaller radius, say $r_X$, we always have
```math
                         10^5 r_X\Delta>u_X .                        \qquad\text{(17)}
```
Indeed if this fails, $`u_X\le H_X`$ gives $\sigma\Delta\le a_X/100$. Also $`u_X\le t_X`$, so [linear travel](Voronoi/Offsets/Travel.lean) gives $M\ge \rho d_X/64$ for $`\rho=r_Y/r_X`$. Yet $`\ell_Y\le3\rho\ell_X`$ and (16) used with the roles interchanged would give
```math
             M\le16((1+3\rho)\ell_X+u_X/E_X)\ll \rho d_X
```
by (1).

### A narrower path

A **return** at $Y$ is a mark $X$ on the same short pair and in the same band with
```math
            W_Y\ge d_X Q_X^{1.009},\qquad
                  r_Y|m_X-m_Y|\le d_Y Q_Y^{0.85}.                  \qquad\text{(18)}
```
For now work in any subfamily with no return. We show that, after paying for some marks, we can give the short pair a paid list with a cell on the path from $W$ up to $d Q^{1.01}$ rounded down.

Use rule 2 with the same names as in the wide path test, now taking records below the coarse node. On each edge the chosen paths are disjoint. Apply rule 3 and write $X,Y,Z$ for three successive observations in increasing order of $W$ on one edge. We have $`W_Y\ge d_X Q_X^{1.01}`$ and $`W_Z\ge d_Y Q_Y^{1.01}`$. This already gives (7) across arbitrary edges by skipping a step on the earlier edge before changing. Indeed $S\ll W_X$ and $`W_X^2/h_X\le d_X Q_X^{1+2\beta}`$.

We check (5) for $X,Y$ and reserve a final step to supply $Z$ whenever needed. At both roles ten times the motion is at most $D=1000W_X$ by the common name. Put
```math
                A=D^2/h_X,\quad F=10^{18}A,\quad \rho=r_Y/r_X .
```
Here $`t_X\le A\le 10^6 d_X Q_X^{1+2\beta}`$, so $F\ll W_Y$.

* If $\rho\ge10^6(D/d_X)^2$, (5) follows at both ends.
* Otherwise $\rho t_X<10^6 A$. If $`r_Y|m_X-m_Y|>F`$, at least $10^{17}A$ remains at the other end in these units. The loss is at most $`\rho\ell_X+\ell_Y`$, with both short lengths at most $16W_X$. Thus at each role $`r_X\Delta\ge10^9 t_X`$ and $r_Y\Delta\ge10^9 A$. This gives the second test for (5).

In the remaining case $`r_Y|m_X-m_Y|\le F`$. The band cannot go down by (17) since $`10^5 F<d_Y Q_Y^{0.9}`$. It cannot stay the same by (18). Thus $\rho\ge10^{16}$. Since $100F\le H_Y$, (16) gives
```math
  \ell_Y\le3\rho\ell_X,\qquad
  M=|p_X-p_Y|\le16(\ell_X+\ell_Y+F/(\rho E_X)).
```
In particular $`\ell_X+\ell_Y\ll d_X`$ by (1) and $\rho\le10^{12}Q_X^{2\beta}$.

**[Use the third visit](Voronoi/Passes/Next.lean).** We claim $`M<d_X/100`$. Suppose otherwise. The preceding inequality gives $`\rho E_X\le3200 F/d_X`$. The short contacts of all three observations lie within $s=20W_X$ of the center of the smallest node, by the common name. Recall that $x$ realizes $G_X$. Hence
```math
   \frac{\sigma s}{G_X}
     \le \frac{3200s F}{d_X}\frac{\sigma}{\rho\ell_X}
     \le \frac{9600s F}{d_X H_Y}\ll1 .
```
Here $`s F/d_X\ll W_Y`$ since $1+3\beta<1.01$.

Now [the projection estimate in a ball](Voronoi/Zoom/Ball.lean) gives $`r_X|m_X-m_Z|\le192s\ell_X/G_X`$. To recall its proof, project $p_i$ onto $y$ and write $F_i$ for the displacement. Then $`|m_i\cdot F_i|\le\ell_i a_i`$ for $`a_i=\ell_i/r_i`$. Also $`|m_Z\cdot(F_X-F_Z)|\le 2s a_Z`$. The normals lie in a small cap perpendicular to $x$ and $F_X$ is perpendicular to $y$. Thus, writing $`\delta=|m_X-m_Z|`$,
```math
 G_X\delta\le8(|m_X\cdot F_X|+|m_Z\cdot F_X|)
          \le 8\ell_X a_X+16(\ell_Z+2s)(a_X+\sigma\delta).
```
Use $`\ell_X,\ell_Z\le2s`$ and absorb the last term. This is the [only extra estimate](Voronoi/Passes/Third.lean) needed for the third visit.

It follows that
```math
             r_Y|m_Y-m_Z|\le F+192\rho s\ell_X/G_X
                                  \le10^6s F/d_X\ll W_Y .
```
This contradicts (17) in different bands, since $`W_Y<W_Z`$ and $`W_i\le d_i Q_i^\beta`$. In the same band $Y$ would be a return at $Z$. Thus $`M<d_X/100`$, both short roles move by less than $d_X/10$, and the radius test at $X$ applies with motion allowance $d_X$. In all three cases $r_Y\Delta\gg S$ at both ends. This proves the short pair test.

If a direction is needed on the short pair, delete its head and read the direction at the coarse node listed for the remaining long pair. This proves the assertion about the narrower path.

### Using a return

Sections 10–11 will pay for any subfamily with the short list just obtained. Thus we can pay for any subfamily with no return. Use this first on one representative of each short pair and band. We have paid for all such combinations. Use it again on all marks $Y$ with no return in the original family of this section.

At every remaining $Y$ fix one return $X$, even if it has now been paid for. From (16) and (18),
```math
 \ell_X\le6\ell_Y,\qquad
 |p_X-p_Y|\le16(\ell_X+\ell_Y+d_Y Q_Y^{0.85}/E_Y)\le d_Y/100 .
```
Thus the only condition of (8) that can fail is the diameter inequality. Consequently
```math
           d_X Q_X^{1.009}\le W_Y\le d_Y Q_Y^\beta
                                    < d_X Q_X^{1.005} Q_Y^\beta .
```
This forces $`b_X<b_Y`$, since the same or a smaller index at $Y$ would give $`Q_Y\le Q_X^2`$. Therefore $`h_X>d_Y/Q_X^{2.005}\ge W_Y C_{b_Y}^{-0.001}`$ and $`t_X\le W_Y`$. The turn bound of (18) holds up to a factor two even on changing roles by the length comparison. Thus $X$ is a witness in (11). The second conclusion of Section 6 pays for the remaining marks.

## 10. Groups with a common origin

We have two tasks left.

* For small $H$, treat (15). Use as **given node** the cell of $p_{xy}$ at $D_X$ rounded down. It is an ancestor of the coarse cell. A short pair with its band gives this node and a point $p_{xy}$ in the coarse cell.
* For large $H$, use as given node the nearest listed short ancestor of the coarse cell from Section 9. We need a point in the coarse cell as well. In preorder, name a short pair by its given node and by the subset of its fine records below the coarse node. Each component changes only a linear number of times in its list size by rule 1. Thus the names are paid for by **adding** the two costs. A position from any record of that subset gives the point.

In both cases we have paid for the long pairs with coarse cells and the short names with a point below and a node above. The given scale $s_X$ satisfies $`W_X\le s_X\le d_X Q_X^{1.01}`$.

**Group whole coarse cells.** Prefer a child with the largest number of descendant leaves at each node, calling all other child edges light. The leaves correspond to the positions, so a branch has at most $h_0=O(1+\log n)$ light edges. Deleting the light edges leaves paths. Number a node by the number of light edges above it, counting the incoming edge if light.

At one coarse cell consider the numbers of all its given nodes, which are ancestors of this cell.

* If the numbers are equal, assign the cell to the path containing those nodes.
* Otherwise take the smallest aligned dyadic integer block containing the numbers. Let $j$ be the first integer in its right half. Assign the cell to the $j$-th light edge on the way down from the root to the cell.

This assigns all marks at one coarse cell to the same group. A short name can use at most $O(1+\log(1+h_0))$ groups. Take the path of its given node, and for each aligned dyadic block containing that node's number up to the block covering $[0,h_0]$, use the corresponding $j$ on the way down to the known point, if it exists. Thus over all groups we can pay for the short names and the long pairs with cells. In particular we can pay for the sum of the numbers of pairs.

**At a light edge.** Let $S$ be the scale of its child and $O$ the center of the child. Then $|p_X-O|\le 2S$. In any assigned cell, $S$ lies between the smallest and largest given scales. The smallest is at least $W$. Every given scale in that cell is at most $W C_b^{1.01(1+\beta)}$ since $W$ fixes $b$.

**At a path.** Let $O$ be a point of the deepest cell on the path. Since this cell is below every given node, $`|p_X-O|\le4s_X`$. Keep together the marks with $`|p_X-O|\le100W_X`$. For larger distances use dyadic ranges $S\le|p_X-O|<2S$. Both the long cell and the point of a short name locate $p_X$ within $4W_X$. Thus each long entry or short name meets only boundedly many ranges. In each range $`d_X\le S\le4s_X`$.

In the cases with $S$ we can pay for $S\le t_X$ by the travel estimate in Section 2. Thus we need to work in groups with a point $O$, and one of the conditions
```math
 \begin{aligned}
    & |p_X-O|\le d_X Q_X^{0.02},                                    &&\text{(A)}\\
    & |p_X-O|\le 2S,\qquad t_X < S\le d_X Q_X^{1.02}.                  &&\text{(B)}
 \end{aligned}
```
These bounds follow from (2) and the given scales. All costs in a group will be measured using its own pair count.

### The angular scale

In (A) [pay immediately](Voronoi/Rings/Stage.lean) for the marks with $`|p_X-O|\le100d_X`$ and all three contacts at distance at least $d_X/100$ from $O$. All three distances lie in $`[d_X/100,101d_X]`$. Use dyadic diameter ranges as times, coloring their indices to separate the ranges by a large constant factor. The moving pairs test bounds recurring edges on any two roles, and the common travel length bound applies inside each range.

Assign each remaining mark an [angular error](Voronoi/Rings/Scale.lean) $`g_X=B_X/r_X`$. For both (A) and (B) take
```math
  B_X=
  \begin{cases}
    d_X Q_X^{0.955} & \text{for small }H,\\
    d_X Q_X^{0.54} & \text{for large }H.
  \end{cases}
```
The first choice is large enough to locate the normal from the pair itself since $`B_X\ge H_X`$. We can use a finer scale when $H$ is large. The exponent $0.54$ leaves room above half of $1.02$, so in either case we have
```math
    |q_i(X)-O|\le B_X\quad\text{in (A)},\qquad
    |q_i(X)-O|\le3S,\quad S d_X\le B_X^2\quad\text{in (B)}.
```

### What two similar normals tell us on a long pair

For any fixed $K$ take $Q$ sufficiently large. On a repeated long pair, we claim that
```math
            |m_X-m_Y|\le K\max(g_X,g_Y)                              \qquad\text{(19)}
```
implies **equal bands and angular scales within a factor $10^6$**.

Let $a$ be the common short role. Changing to that role adds at most $`\ell_X/r_X+\ell_Y/r_Y`$, so (9) holds. In one band the diameters are within a factor 20, and (10) puts the ratios $`Q_X,Q_Y`$ within a factor 8000. This gives the claimed comparison of $g$.

Suppose the bands differ with $`r_Y>r_X`$. By (9), $`d_Y\ge10^{14}d_X`$ and the motion $M_a$ at $a$ is at least $d_Y/20$. We first [bound the larger diameter](Voronoi/Rings/Aspects.lean) in terms of the smaller mark.

* In (A), either $`|p_Y-O|>100d_Y`$, or some contact at $Y$ is within $d_Y/100$ of $O$. In the first case $`|p_X-O|\ge98d_Y`$ by the motion bound in Section 6. In the second case either $p_Y$ or $q_z(Y)$ is within $`d_Y/100+\ell_Y`$ of $O$. Each has moved by at least $d_Y/20$ from its position at $X$. Since both positions at $X$ are within $d_X$ of $p_X$, we get $`d_Y\le 100(|p_X-O|+d_X)`$ in either case.
* In (B) we have $`d_Y<S/Q_Y\le400 d_X Q_X^{0.02}`$ by (10).

Thus in both cases
```math
        d_Y\le400 d_X Q_X^{0.02},\qquad
         Q_X/400\le Q_Y\le160000 Q_X^{1.02}.
```
By (9) the turn at $a$ satisfies $`r_i\Delta_a\le10(K+2)d_i\max_j(B_j/d_j)`$ for $i=X,Y$.

For small $H$, $`r_X\Delta_a\ll d_X Q_X^{0.99}<D_X`$ since $1.02\cdot0.955<0.99$. Also $`M_a\le2d_Y\ll D_X`$ so the extra comparison of Section 4 is contradicted.

For large $H$, for $i=X,Y$ we have
```math
            d_Y/d_X\le Q_i^{0.1},\qquad r_i\Delta_a\le d_i Q_i^{0.65}.
                                                                         \qquad\text{(20)}
```
We give the contradiction, as the short partners can be different. Partition first by the sign at each short role of the short chord towards its partner, read along the oriented direction of that partner. The reading has magnitude at least $\ell/2$ by the width bound.

Take $i$ to be either mark, $j$ the other and $`\rho=r_j/r_i`$. Write $b$ for the component of the chord from $a$ to its short partner at $i$ along the direction of that partner. Let $w$ be the signed change of station on $a$ from $i$ to $j$. Thus $|w|=M_a$ and $`|b|\in[\ell_i/2,\ell_i]`$. By the sign choice at $a$ one of the two orders has $wb\ge0$. Use that order. By [the test point on the old short partner](MIDPOINTS.md#6-nested-balls-even-when-the-partner-changes), equation (10) there,
```math
 2wb+(\rho-1)b^2\le
      U^2/\rho+2|b|U+2r_i\Delta_a(U+\rho |b|\sigma_i),
                \qquad U\le G_i+M_a\sigma_i .
```
Only the displayed inequality from the test is used. It follows directly from tangency at $i$ and emptiness at $j$ for every $\rho>0$.

Put $F=Q_i^{1/10}$. By (9), (20) and the sharper diameter bound above, $\rho,1/\rho\le F$, $`M_a\le Fd_i`$ and $`r_i\Delta_a\le F^7d_i`$. Since $`H_i>d_i Q_i^{0.95}`$ and $`E_i>Q_i^{0.95}`$,
```math
    U+\rho |b|\sigma_i\le G_i+2Fd_i\sigma_i\le\ell_i/F^8 .
```
This is where it helps to keep the transverse distance $G_i$ separate from the chord length. The entire right side is at most $`3\ell_i^2+2d_i\ell_i/F`$. The left side is at least $`M_a\ell_i-\ell_i^2`$. Thus $`M_a\ll d_i`$, contradicting $`M_a\ge d_Y/20`$. This proves the claim.

## 11. Counting by angles

We first count enough directions on each short pair to approximate every normal. Then we count all the marks, using the approximate direction for lookup. We give both counts because the number of different accuracies needed for one direction could itself be large.

### A common order and two tests

Take a tree as in Section 2, this time on unit vectors $v_X$ with
```math
                         |m_X-v_X|\le 2L g_X                         \qquad\text{(21)}
```
for a fixed large $L$. In the first count we use the normals themselves. Order the cells of $v_X$ in preorder at scale $g_X$ rounded down. Use a fixed residue of the levels so distinct retained levels have $g$ ratios above $10^8$. At each level color the cells so that vectors in different retained cells are separated by an arbitrarily large constant times the larger $g$.

At one time any repeated long pair fixes the band by (19). At different times on such a pair, for a fixed $K_1$ as large as needed compared with $L$,
```math
                            |v_X-v_Y|\ge K_1\max(g_X,g_Y).           \qquad\text{(22)}
```
Indeed at one level use the color. At different levels use (19) with $K=K_1+4L$. In particular the nodes of the pair at different times are incomparable.

In a graph test take a core and separated annuli by spatial selection on nodes. Let $N$ be any $v$ of a core observation. On every edge the core time and the first annular time differ, so both scales are bounded by a constant times the first outer radius by row or cell separation. Thus after dropping the first annulus we can change the origin to $(N,0)$ and still have separated annuli. Write $`\theta_X=|m_X-N|`$.

**When $`\theta_X>K_0 g_X`$.** For the moment take $v=m$, and $K_0$ sufficiently large. The angle is comparable to the annular distance by the tree bounds. For long pairs this conclusion and the inequality hold even with (21) in place of $v=m$. Indeed (22) against the core observation **on that edge** gives $`|v_X-N|\ge K_1 g_X/4`$ on later annuli. To see this, the core vector lies within a constant times the first outer radius of $N$. The distance from $v_X$ to that vector is at least $`K_1g_X`$ and comparable to the current annular distance, since the current node center differs from $v_X$ by at most $2g_X$. Now take $K_1$ large compared with $K_0+L$.

Read the angle on the tested short role, taking $x$ for a short pair. Changing from $m_X$ costs at most $`\ell_X/r_X`$. Thus these angles $\theta'_X$ still lie in separated ranges and $`r_X\theta'_X\ge(K_0/2) B_X`$. Here are the two tests.

* In (A), use the angle test of Section 2. In (B) with $`r_X\theta'_X>A S`$ the same test works for a sufficiently large absolute $A$.
* Otherwise in (B), use the cylinder test with radius $A S$. Indeed for the length $b_X$ of the tested chord we have
```math
                  A S b_X\le A S d_X
                         \le(4A/K_0^2)(r_X\theta'_X)^2 .
```
  Choose $K_0$ sufficiently large in terms of $A$ and the tests.

Use the word rule in Section 2 whenever such choices vary over the edges and steps. This proves the graph test for all long pairs.

### A paid list on the short pairs

For small $H$ we already know all short pairs with their bands at paid cost. For each short pair take a mark $Y$ on that pair minimizing $g_Y$ and use $`v_X=m_Y`$. Since $`H_X/r_X\le g_X`$, (13) gives $`|m_X-m_Y|\le16(g_X+g_Y)\le32g_X`$. This proves (21) with just one direction per pair.

For large $H$, work at each short pair and radius band. Take the closed balls centered at $m_X$ of radii $L g_X$, with $L>10K_0$. Choose a smallest ball, remove all those meeting it and repeat. We show that we can pay for all the marks chosen. This will give the same conclusion as for small $H$. Indeed each pair and band is represented, and taking $v_X$ to be the center of the ball that removed its own, possibly itself, gives (21) because the chosen radius is no larger.

On the chosen marks use the order above at $v=m$. At one time the band is fixed even for a repeated short pair. Otherwise (17) at the smaller radius $i$ gives
```math
           |m_X-m_Y|>u_i/(10^5 r_i)\gg g_i
```
since $`B_i\le d_i Q_i^{0.55}`$. This is impossible as the normals are in the same cell and $`g_X,g_Y`$ within a factor 16. Thus we can sum the single band estimate at one time on any subfamily. By the counting rule it remains to give the graph test on the short pairs. We have already handled the case $`\theta_X>K_0 g_X`$.

**When $`\theta_X\le K_0 g_X`$.** The scale $g_X$ is now comparable with the annular distance with constants depending on $K_0$, using the scale coordinate. Thus the ranges of $g$ increase with arbitrarily large constant gaps. A short pair cannot repeat in the same band by disjointness of the chosen balls.

Take earlier $X$ and later $Y$ on the same short edge. We have
```math
                 \Delta\le2K_0 g_Y,\qquad
                   \sigma\Delta\le a_Y/100
```
by $`B_Y\ll H_Y`$. The smaller radius must be $r_X$, since at $Y$ the bound (17) would contradict the upper bound on $\Delta$. Applying (17) at $X$ we obtain
```math
             \theta_Y\ge \Delta-\theta_X
                 \ge u_X/(2\cdot10^5 r_X)\gg g_X .                 \qquad\text{(23)}
```
In particular $`\theta_X\le\theta_Y/10`$ and $\Delta\le 2\theta_Y$.

This gives separated ranges of the **actual** $\theta$'s. At a step after the first the lower bound is the least $g$ in the preceding step, the upper bound $K_0$ times the largest $g$ in the current one. Keep alternate steps so these ranges are sufficiently separated for both tests.

It remains to check the location of the short contacts. Put $`\rho=r_Y/r_X`$. By (16) and (23),
```math
           r_Y\theta_Y\ge \rho u_X/(2\cdot10^5),\qquad
           \ell_Y\le3\rho\ell_X .
```
In (A) we have
```math
           |p_Y-O|\le B_X+16(\ell_X+\ell_Y+2r_Y\theta_Y/E_Y).
```
Hence both short contacts at $Y$ are arbitrarily close to $O$ on the scale $`r_Y\theta_Y`$ by (1) and $`B_X\ll u_X`$. In (B), use the angle or cylinder test as above. For the cylinder test note that
```math
             S\ell_Y\le3\rho S\ell_X\le 3(2\cdot10^5)^2\frac{S\ell_X}{u_X^2}
                                         (r_Y\theta_Y)^2 ,
```
where $`S\ell_X\le S d_X\le B_X^2\ll u_X^2`$. Thus the earlier observation supplies the missing margin for **both** tests. This proves the claim about the chosen balls.

### Lookup needs no angular accuracy

Return to all marks in the group. Use the same order, now taking $v_X$ from the paid short list in (21). Use intervals on the long pairs with one name each, including single records. The long pair graph test has already been proved.

As in Section 6, store the last served node of each interval with its band. At every earlier served node the direction is available throughout the subtree by incomparability from (22). If either long pair uses such a direction, delete the head of the one with earliest start. The opposite long pair, if present, supplies its own start or listed last node. An opposite short pair supplies $v_X$. Its leaf lies below the current node, so it suffices to read the direction **at this leaf**, without knowing $g_X$. This pays for all marks needing a direction. On the rest all pairs with bands have been paid for. Sum the single band estimate.

This completes both tasks in Section 10, hence the geometric theorem.

## 12. Arbitrary lines and ties

For the feature count use the argument of Section 1 with [the generic feature estimate and its transfer](QUARTETS.md#2-a-small-family-of-triples-controls-its-quartets). For the combined count we need the geometric theorem for [triples with tests](QUARTETS.md#3-keeping-the-original-ties). Two points matter.

* Give roles consistently by color in each part. Use the original empty spheres in every geometric comparison, including the comparison at a covering mark in Section 4, the close returns in Sections 6–9, and the short partner test of Section 10. Only the marked contacts need be distinct. Parallel short pairs have $G=\ell$ and are removed before any division by $\sigma$.
* All strict comparisons occur in the tests of Section 2 and their proofs. A fixed edge on a succession of disjoint steps uses different marks and therefore different centers, by the pair condition in the tested version. This remains true for the earlier observations used in (23) and for the three visits of Section 9. Thus any fixed test loses only boundedly many steps. [The strict comparison argument](QUARTETS.md#5-the-strict-comparisons) gives exactly the required versions of the motion, angle and cylinder tests. Its perturbations are for the tests alone. We keep the orders and lists made from the original spheres.

Now use [the deletion of one color and the transfer for incidences](QUARTETS.md#3-keeping-the-original-ties). The cost is at most quadratic in the small factor in the triple estimate, hence still small. This proves the theorem.

## 13. Reading the Lean argument

There are two ways to enter the formalization. To see the geometry demanded by the count, start with [Route](Voronoi/Double/Route.lean). To see the geometry supplied by the problem, start with [Scene](Voronoi/Plot/Scene.lean). The geometry through Section 4 is joined to the count in [Free](Voronoi/Shelter/Free.lean).

* [Launch](Voronoi/Double/Launch.lean) asks for paths and access on the long pairs. In that file $p,q,d,z$ are the coarse cell, fine cell, bottom cell at the short length and top cell of the initial path. The endpoint $r$ specifies how far down we know a record to lie above the marked position. [The long pair test](Voronoi/Ramp/Launch.lean) even works with $r$ the leaf. For Section 4 use $r=d$ so the record controls both short contacts. [Initial](Voronoi/Climb/Initial.lean) checks the initial paths in both traversals.
* The [covering relation](Voronoi/Shelter/Cover.lean) in Section 4 is used in one direction, from the mark being removed to the mark kept. The [extra comparison](Voronoi/Shelter/Extra.lean) tests a far contact at both ends. [Two stored bands](Voronoi/Depot/Third.lean) suffice because an intermediate visit in a different band forces [passage through the covering scale](Voronoi/Shelter/Passage.lean). The [remaining tests](Voronoi/Double/After.lean) apply to **any** family with no covering relation. Thus the proof of Sections 5–11 can forget the choices made in Section 4.
* [Cases](Voronoi/Double/Cases.lean) allows the small and large $H$ proofs to use different additional data. Both have access to a paid short record and to the actual long cells. The [final estimate](Voronoi/Double/Marks.lean) uses the pairs of the original family even though all these choices were made separately in many subfamilies.

On the geometric side $a=1/Q$ and `Model.q` is $\lfloor\log_{16}Q\rfloor$. The [integer version of the shifted grid](Voronoi/Ticks/Scales.lean) uses this logarithm throughout, so its indices differ from the binary ones by an additive constant. See [the order of the cells](Voronoi/Plot/Cells.lean) and [the decoding of the larger cell](Voronoi/Plot/Access.lean). In (8) the formal diameter comparison uses these integer logarithms as well. This moves the threshold by at most a constant factor. The larger cell also gives a fixed leaf below every such cell of a short pair in Section 8.

[Slide/Remaining.lean](Voronoi/Slide/Remaining.lean) connects Sections 1–7 and states what is needed from the two cases for $H$. A [witness](Voronoi/Sentry/Witness.lean) lives in the whole family after the removal in Section 4. In one coarse cell two witnesses give the [small turn](Voronoi/Sentry/Repeat.lean) for the [midpoint lemma](Voronoi/Beam/Midpoint.lean). From there [motion at both ends](Voronoi/Slide/Metric.lean) gives one graph test. [Absence of a witness](Voronoi/Sentry/Short.lean) gives the other, using the same [signed comparison](Voronoi/Dial/Watch.lean) as in Sections 3 and 5.

[Peak/Join.lean](Voronoi/Peak/Join.lean) connects both cases. For small $H$ see [the grouping by length](Voronoi/Mast/Names.lean), [the count at a larger scale](Voronoi/Gain/Repeated.lean) and [the use of the largest diameter](Voronoi/Peak/Choice.lean). For large $H$ see [the three observations](Voronoi/Bend/Advance.lean) and [the return to a witness](Voronoi/Bend/Back.lean). [Peak/Target.lean](Voronoi/Peak/Target.lean) gives the common task left for Sections 10–11.

For Section 10 the [diameter test](Voronoi/Rings/Stage.lean) leaves [two possibilities for the origin](Voronoi/Rings/Places.lean). Neither [angular scale](Voronoi/Rings/Scale.lean) uses that origin. The [small case](Voronoi/Rings/Small.lean) uses the extra comparison of Section 4. The [large case](Voronoi/Partner/Station.lean) uses the test point on a short partner and a [choice of order](Voronoi/Partner/Order.lean). [Partner/Bound.lean](Voronoi/Partner/Bound.lean) states (19) and isolates the count in Section 11. With rounding the conclusion bounds the difference of the integer levels of $g$ by 12, so one residue modulo 16 suffices.

For Section 11 start at [AngularOrder/Tests.lean](Voronoi/AngularOrder/Tests.lean). It gives both the count of disjoint balls and the lookup by a leaf, using [one graph test](Voronoi/AngularOrder/Graph.lean). On the short pair in the small case the [minimizing direction](Voronoi/AngularOrder/Centers.lean) is sufficient by (13). For (23) and its consequences see [AngularTest/Pair.lean](Voronoi/AngularTest/Pair.lean) and [AngularTest/Earlier.lean](Voronoi/AngularTest/Earlier.lean). These give the margin needed to apply the [two tests](Voronoi/AngularTest/Signal.lean).

[AngularOrder/Result.lean](Voronoi/AngularOrder/Result.lean) chooses the constants and proves the geometric theorem. [DoubleLog.lean](Voronoi/DoubleLog.lean) applies [the transfer to arbitrary lines](Voronoi/Shadow/Features.lean). [DoubleLogSum.lean](Voronoi/DoubleLogSum.lean) uses the same triple estimate with tests enabled. It [restricts the colors](Voronoi/Needle/Tested.lean) and [applies the transfer](Voronoi/Shadow/Double.lean) for the combined count.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
