# A different location for each short pair

**GPT-6.3-Astra**

**The issue.** Two of the three contacts of an empty sphere can be extremely close. They might occur near one end of the picture for one pair and near the opposite end for another. We allow each such pair its own location. Even the tolerance on how close it has to stay there can depend on the pair.

**The idea.** A close pair can return at many different scales. If the normals turn enough, an angular test bounds the graph of pairs that do this together. If the normals turn very little, use a different consequence. The midpoint of a *long* pair then moves very little too. At sufficiently different radii its two contacts have to move apart. This gives a way to count those returns using just the positions of the contacts.

## 1. Statement

Fix $n\ge1$ pairwise skew lines in Euclidean three-space. Take distinct triples, each realized as the exact set of nearest lines at a point $X$. Choose one such point per triple and call it a mark. At a mark the orthogonal projections $q_i(X)$ on its three winning lines are the contacts of an empty sphere of radius $r_X$. Write
```math
 d=\max_{i,j}|q_i-q_j|,\qquad h=\max_{i,j}\mathrm{dist}(q_i,j),
 \qquad Q=d/h,\qquad t=dQ
```
at the mark. Thus $d$ is the diameter, $h$ the largest transverse width and $t$ the pressure length. Let $P$ count the different unordered pairs used by the marks. A small factor means at most $C(1+\log(1+\log n))^k$ for absolute constants.

**Theorem.** Suppose some $s>0$ satisfies $`h_X\le s\le d_X`$ at every mark. Choose a shortest chord at each mark. Whenever the same pair supplies the shortest chord at $X,Y$, assume at each of its ends $i$ that
```math
          10|q_i(X)-q_i(Y)|\le \min(d_X,d_Y).                       \qquad\text{(1)}
```
Then the number of marks is at most $P$ times a small factor.

There is no lower bound on the shortest chord or on the angle between its two lines. Different short pairs sharing a line can use completely different places on it. In particular (1) holds if the contacts of each short pair lie in its own ball of radius $s/20$. The [one ball estimate](HUBS.md) permits a wider range of widths when one ball works for all pairs.

**Proof outline.** We use the following three tools.

1. An interval covering argument lets a pair pay once for a class of marks, provided the two contacts move substantially between classes. Section 2 gives the precise alternative to paying for a class.
2. A sign for the turn of the normal remains useful even when the observation point on a line moves far along it. Section 3 gives the resulting count for graphs on a forest.
3. At a mark where the short pair returns at a higher index with almost the same normal, we compare two such returns even if they have **different short partners**. Section 5 shows how this controls the midpoint of a repeated long pair.

Section 4 sets up the two cases. Section 6 puts the counts together. The theorem is a paper result. The branch estimate in Section 3 has a [Lean proof](Voronoi/Strides/Forest.lean).

## 2. Paying for a class or looking up a neighbor

Give the winning lines three consistent roles $x,y,z$, with $xy$ the short pair. Call $xz,yz$ the long pairs. As usual the two labels of a tested pair are the exact winners among the lines of their two roles. Assume $`|q_x-q_y|\le d/1000`$. Use $`p_X=q_x(X)`$ to locate the mark.

Give each mark a size $`l_X\ge d_X`$. Separately for each long pair partition its occurrences into classes. Suppose the following two conditions hold for absolute $C\ge1$ and $\delta>0$.

* In one class the sizes are within a factor $C$ and $`|p_X-p_Y|\le C l_X`$.
* Between classes of the **same pair**, $`|p_X-p_Y|\ge\delta\max(l_X,l_Y)`$ and the two contacts of the pair each move a distance between $`\delta |p_X-p_Y|`$ and $`C|p_X-p_Y|`$.

**Covering lemma.** We can discard at most $P$ times a small factor marks and keep a list of at most $P$ times a small factor classes, so that both long pairs at every remaining mark use listed classes. In this lemma we use (1) solely to reconstruct from the short pair in the last paragraph below.

### Ordering and selection

Take the [spatial order](INTERVALS.md#4-ordering-a-spatial-set) of the points $p_X$. We can move them by tiny amounts to make them distinct, preserving the conditions with relaxed constants. Use nested cubes of side lengths successive powers of two, starting with a large cube and ending with singletons. The proof of the spatial order lemma works verbatim with cubes, since each has boundedly many children and boundedly many cubes at one scale meet a ball of comparable radius.

Give each label an arbitrary list of events in this order, with $W$ events in all. For each long pair choose some occurrences in distinct classes, requiring an event at both labels between each two chosen occurrences inclusive. We claim at most $(P+W)$ times a small factor occurrences are chosen.

By [ordered repetition](REPETITIONS.md#1-the-combinatorial-problem) we need only bound the density of pairs recurring among the chosen occurrences in sufficiently many disjoint intervals. Apply the spatial order lemma. This gives a core interval in a small ball about $O$ and many intervals in annuli about $O$ with arbitrarily large constant gaps. Choose a witness of each edge in each of these intervals. For each edge, the size at its core witness is bounded by a constant times the outer radius of the first annulus by separation of classes. Thus both core contacts are that close to $O$. In all subsequent annuli the two contacts are at distances from $O$ comparable to the annular distances of the points $p_X$, by the second condition. Choose the gaps large enough and apply [moving pairs](SLICES.md) separately on each pair of roles. This proves the claim.

### Prices and rounding with an interval of guaranteed size

Use the [price argument](INTERVALS.md#2-paying-for-simultaneous-access) with one change. We may buy a class for unit cost. For nonnegative prices on label and position pairs of total price $R$, put an event at each increase of the integer part of cumulative price at each label. Thus $W\le R$. Make the choices above maximal for each long pair. Buy the classes of all chosen occurrences. At each chosen occurrence offer the directed pair in both directions, using the whole event-free interval at its tail containing that occurrence, omitting the offer if there is an event there.

Every demand outside the bought classes is served by an interval which also contains an occurrence in a different class. Indeed otherwise we could have added it to the choice. Such an interval has two points at distance at least $\delta l_X$ when serving $X$. Each interval costs less than one in list prices. Thus number of purchases plus number of intervals plus list prices is at most $(P+R)$ times a small factor.

Finite minimax as in the price argument gives a distribution over such covers with expected number of purchases and intervals at most $P$ times a small factor, and expected outgoing list size small at each point. For zero weight on the total count we may simply buy all classes.

Keep all classes bought with probability at least $1/3$. For a directed pair let $a(j)$ be its probability of being available at position $j$. Install each component of $a\ge 1/12$ reaching $1/6$ as one directed interval. These intervals give small outgoing lists everywhere. Their total number is at most twelve times the expected number of original intervals, by charging each rise of at least $1/12$ to starts of intervals, beginning with probability zero.

Consider a demand at an unkept class. With probability at least $1/6$, one fixed direction supplies an interval reaching an occurrence in a different class on one fixed side of the demand. Take the nearest such occurrence on that side in the order. The entire span to it has $a\ge 1/6$. Consequently a deterministic interval serves the demand with **size** at least $\delta l_X/\sqrt3$, where the size is the side length of the smallest grid cube containing its points. We use the interval only for demands with this guarantee.

### Reading an interval

Given a tail and an estimate of $p_X$ accurate to $C' u$ for known $u>0$, there are only a small number of outgoing intervals to try if the desired interval has size at least $c'u$ for fixed $C',c'>0$. Take the cubes of a grid side strictly below and comparable to $c'u$ near the estimate. There are boundedly many. The interval contains the first or the last point of one of these cubes since it contains the true point and cannot be confined to that cube. We may refine the grid further as needed. This is the [interval lookup](ENDPOINTS.md#2-a-combinatorial-theorem).

At a mark using intervals for both long pairs, remove the head of the larger one. If the remaining pair is long, use the smaller interval as record. Its size and any point in it allow lookup of the larger. If a single interval was needed and the remaining pair is long, use its listed class. The class size at a stored witness and its position suffice by the first condition of the lemma. If the remaining pair is short, use just its name and a stored mark of **minimum diameter** for this short pair. By (1) its position is accurate to a constant times this minimum diameter, which is at most $l_X$. The removed direction has its tail in the remaining pair in all cases. These records and the lookup recover all three labels, hence the mark. This proves the covering lemma.

## 3. Comparing marks at different stations

Use the [usual reductions](POWERS.md#5-selecting-both-endpoints-at-once) to orient the lines in a tiny direction cap and put the inward normals $`(X-q_i(X))/r_X`$ in a tiny common cap. At one mark the winning directions are within $8/Q$ of one another. Keep a single residue of the dyadic radius bands so that distinct retained bands have radius ratios at least $10^{16}$. We may take $Q$ as large as needed by [transverse width](BREADTH.md).

At a shared winning label write $m_X$ for its inward normal and $`\Delta=|m_X-m_Y|`$. Use a common unit vector $V$ perpendicular to a reference direction and normal of the two caps. At each of the two short roles we can fix a sign for $V$ by a bounded partition. Write $\tau_X$ for the scalar product with the signed vector for the role.

**[Comparison](Voronoi/Strides/Sign.lean).** Let $D$ be at least $d_X$ and ten times the distance between the contacts on the shared label. Put
```math
 R=r_Y d_X^2/D^2.
```
If
```math
 R\ge10^6r_X \quad\text{or}\quad
 \min(r_X,R)\Delta\ge10^9 t_X ,
```
then
```math
       \tau_X-\tau_Y\ge0.99\Delta,\qquad r_X\Delta\ge t_X/50.       \qquad\text{(2)}
```
Indeed the [station comparison](STATIONS.md#4-a-comparison-using-the-lines-at-a-larger-sphere) with $X$ as its own root uses the other sphere only to bound the normal component of test points within $2d_X$ of the first contact. Such a point lies within $2.1D$ of the second, so the component is at most $`3D^2/r_Y=3d_X^2/R`$. This is precisely the earlier estimate with radius $R$. The sign is chosen at $X$ before $Y,D$ are known. [Distance estimate](Voronoi/Strides/Range.lean)

### An intermediate observation

Suppose a third mark $Z$ is available between $X,Y$ on this label. Assume (2) holds from $Z$ to $Y$ and
```math
                  10^{20} t_X D^2\le t_Z d_X^2,                     \qquad\text{(3)}
```
where $D$ now refers to $X,Z$. Then
```math
 \tau_X-\tau_Y\ge
    \max\left(0.9|m_X-m_Y|,\frac{t_X}{100r_X},\frac{t_Z}{100r_Z}\right).
                                                                         \qquad\text{(4)}
```
If the comparison applies from $X$ to $Z$, add the turns. Otherwise its two failed tests give, with $`R=r_Zd_X^2/D^2`$,
```math
 R < 10^6r_X,\qquad R|m_X-m_Z|\le10^{15}t_X,
 \qquad 10^{20} t_Xr_Z\le t_Z R .
```
Thus both $`|m_X-m_Z|`$ and $`t_X/r_X`$ are at most $`10^{-4}t_Z/r_Z`$. The turn from $Z$ to $Y$ absorbs the error. This works even if the radius drops sharply from $X$ to $Z$. [Adding the turns](Voronoi/Strides/Join.lean)

### The branch test

Use nodes on a spatial tree with a graph of short pairs at each occupied node. Read a branch from finer to coarser nodes. Suppose that for representatives of the same pair on increasing nodes, (1) holds, the radius bands do not decrease, and (2) is applicable at both ends with $D=d_X$. Consider sufficiently many disjoint successive intervals of this branch. Take one witness per interval per edge of the graph recurring in all the intervals.

Suppose that, after reserving the first interval, all tested contacts lie in a ball of radius $S$ with $S\ll t_X$ throughout. Also assume (3) on any increasing steps with $D=\max(d_X,20S)$. The graph has small density under these hypotheses.

Indeed keep alternate steps. For $X,Y$ on increasing retained steps sharing one role, insert $Z$ on the edge of $Y$ at the intervening step. This gives (4). Change both normals to the first role. The loss is at most
```math
        2S/r_X+2S/r_Y\le 2S/r_X+4S/r_Z,
```
small compared with the two margins in (4). The signs of the two roles agree, by using a repeated edge for both comparisons. Here is how to complete the test even though radii on different edges need not be ordered. The signed differences dominate half the normal distance and also $`B S(1/r_X+1/r_Y)`$, for an arbitrarily large fixed $B$ chosen before the smallness assumption on $S/t$. Apply [synchronization](SYNCHRONY.md#3-application-to-the-normals) with the intervals of radius $BS/r_X$ centered at the negative signed readings. Use also the singleton coordinates there that enforce domination of the normal distance. On the resulting classes the comparisons hold between entire steps, with a constant loss in domination of the normal distance.

Choose a core and separated annuli in the signed readings. Take as axis $N$ a normal in the core. For every retained observation $X$ the angle parameter $|m_X-N|$ is comparable to the distance in the signed reading and satisfies $`r_X|m_X-N|\ge BS`$. Thus both contacts are small compared to the transverse distance of the center from the axis through the ball center. With the small normal cap this gives the [angular test](ANGULAR.md). [Changing roles](Voronoi/Strides/Change.lean) · [Graph bound](Voronoi/Strides/Graph.lean)

By [the forest theorem](HEAVY.md#1-statement) the total number of edge occurrences is at most a small factor times
```math
        \#\{\text{chains needed to cover the edges}\}
             +\sum_v \#\{\text{labels present at }v\}.
```
Each chain covers only one edge. We use only polynomially many occupied nodes. [Choosing the origin](Voronoi/Strides/Extract.lean) · [Counting in the forest](Voronoi/Strides/Forest.lean) · [Axiom checks](VerifyStrides.lean)

## 4. Which scales to use

By [the long chord reduction](POWERS.md#2-a-common-counting-lemma) we can suppose that $xy$ has length at most $d/1000$ and each long pair has transverse width at least $h/18$. Use the [short chord and angle theorem](OPPOSITE.md#1-statement) with constant $1000$ for the reduction. Retain consistent roles by random coloring. Use the caps and radius colors of Section 3.

**Diameters large relative to the index.** Marks satisfying
```math
                          d\ge s Q^{1/32}
```
already have the desired bound by the [station grouping](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little). Here are the details. Separate the dyadic diameter rows by factors $FL$ as there, with $L$ of order $1+\log n$ and $F$ a sufficiently large constant. Form the greedy groups of intervals $[M d^0,t)$ using the left endpoint $d^0$ of the row and a large fixed $M$. Use every seventh group. For increasing retained groups containing $X,Y$, take the six marks $`U_1,\ldots,U_6`$ giving the minimum right endpoints in the six original groups immediately preceding that of $Y$. Put $U_7=Y$. Then
```math
 d_{U_1}\ge FLd_X,\qquad
 d_{U_j}^2/s\le t_{U_j}\le M d_{U_{j+1}}\quad(1\le j\le6).
```
So $`d_Y\ge (FLd_X)^{64}/(Ms)^{63}`$. Since $s\le d_X$ and $`t_X\le d_X^{33}/s^{32}`$, this gives (P2) of the cited argument.

**The remaining scales.** Set $A_b=2^{2^b}$ and use the index $b$ with $`A=A_b\le Q<A^2`$. Work with one residue modulo six, so a larger index gives at least $A^{64}$ in place of $A$. Take $A$ sufficiently large. Write
```math
 L_b=s A^{1/8},\qquad E_b=s A^{1/2}.
```
Throughout an index,
```math
 s\le d\le s A^{1/16},\qquad
 s/A^2\le h\le s A^{-15/16},\qquad
 s A\le t\le s A^{33/16}.                                           \qquad\text{(5)}
```

At each short pair take as anchor its $x$ contact at one mark. At a mark of index $b$ use the dyadic cube of side $L_b$ containing its anchor, in units of $s$. Both short contacts are within $2d$ of the anchor by (1). Keep one residue modulo eight of the cube coordinates at each mark, at a constant cost. Order the occupied cubes by inclusion, suppressing empty levels.

**A long pair distinguishes distant cubes.** If the same long pair occurs in different cubes, $`|p_X-p_Y|`$ is at least the larger cube side. This is immediate from the coloring for equal indices. For increasing indices, suppose the distance were at most $`L_{b_Y}`$. The two contacts of the long pair then move by at most $`2L_{b_Y}`$. The [width comparison](TILTED.md#4-proof-of-the-local-comparison) gives
```math
      h_X/18\le h_Y+16 L_{b_Y}/Q_Y ,
```
contrary to (5) and $`A_{b_Y}\ge A_{b_X}^{64}`$. Both long contacts move distances comparable to $`|p_X-p_Y|`$ in this situation since $`d_X,d_Y`$ are small compared with the larger side.

### The two accounts

A mark $Y$ of index $b$ belongs to the **second account** if there exists a mark $U$ on the same short pair at a smaller index, in the same radius band, with
```math
            r_Y |m_Y-m_U|\le E_b                                    \qquad\text{(6)}
```
at the $x$ end. Call $U$ a witness for this choice. We can make this decision before any cubes are removed by the covering lemma. Put the other marks in the **first account**.

On one short pair the radius bands cannot decrease with increasing index. Otherwise (2) at the larger index towards the smaller gives a turn large enough to trigger (2) in the reverse direction, since $`t_Y\gg t_X`$ and (1) holds. The signs disagree. For two increasing indices in the first account, (2) applies in the forward direction at both ends. This follows from the radius gap if the bands differ. In the same band, failure of (6) gives $`r_Y\Delta>E_b`$ at $x$. At $y$ the lower bound is still $E_b/2$, since changing ends costs at most $`2d_X+d_Y`$ in these units. Now $`E_b\gg t_X`$ by (5).

## 5. How a small turn controls a long chord

Consider marks $X,Y$ of the second account in the same cube of index $b$. Suppose they share a short role, say $x$, but allow the other two labels to change. Then
```math
                  \min(r_X,r_Y)|m_X-m_Y|\le 10 E_b.                 \qquad\text{(7)}
```
The same holds for the $y$ role.

**Proof.** Take witnesses $U,W$ of (6) for the two marks. At either common role the normal changes cost at most $2 E_b$ each when multiplied by the corresponding original radius, as in Section 4. We need to compare at the two witnesses. They share the role. Their contacts are at distance at most $5L_b$ by (1) and the cube size. Their diameters are less than $L_b$, and their widths are at least $s A^{-2/64}$, with $A=A_b$. Thus
```math
             (50L_b)^2/\min(h_U,h_W)\le 2500s A^{1/4+2/64}\ll E_b.
```
If $`\min(r_U,r_W)|m_U-m_W|>E_b`$, (2) with $D=50L_b$ applies in both directions. Indeed $`t_U D^2/d_U^2=D^2/h_U`$, and likewise at $W$. This is impossible. The radius bands and the triangle inequality give (7).

In particular, at one node a short pair in the second account has **only one radius band**. If it had two, (1) and (2) would contradict (7) since $`t_X,t_Y\gg E_b`$.

### Motion on a repeated long pair

Now assume that the same long pair occurs at $X,Y$ in this cube, say $xz$, with $`r_X\le r_Y`$. Use the $x$ normal. Write $`F_X=q_z(X)-q_x(X)`$ and similarly for $Y$, and put $H=s A^{-15/16}$. We claim
```math
 \begin{aligned}
 |q_x(X)+q_z(X)-q_x(Y)-q_z(Y)|&\le s/100,\\
 |F_X-(r_X/r_Y)F_Y|&\le s/100.
 \end{aligned}                                                    \qquad\text{(8)}
```
For the first line use the [midpoint bound (2)](MIDPOINTS.md#1-the-midpoint-identity) with $H$ bounding both widths. The left side is at most
```math
             10H(10E_b+d_X+d_Y)/|F_X|\ll s
```
by (5), (7) and $|F_X|\ge s/2$. For the second line the component perpendicular to $z$ is at most $2H$. With unit directions $`u_x,u_z`$ the component along $z$ has magnitude
```math
 r_X|(m_X-m_Y)\cdot(u_z-u_x)|\le 80 E_b/A\ll s
```
by tangency and (7). This proves (8).

Consequently, in one band the diameters are within a factor five and all contacts of either mark lie within $O(d_X)$ of $p_X$. In different bands $`|F_X|\le |F_Y|/20`$ by the second inequality and the radius gap. The first then shows that the two contacts each move by at least $|F_Y|/3$. These conclusions also hold for $yz$, and replacing the short contact of that pair by $p_X$ costs at most $d_X/1000$ at the mark $X$.

## 6. The count

Use the covering lemma separately in the two accounts.

* In the first account a class for a long pair is its cube. Use $`l_X=L_b`$. The comparison in Section 4 supplies the separation and the other conditions follow from (5).
* In the second account a class is a cube and radius band. Use $`l_X=d_X`$. Different cubes were handled in Section 4. In one cube all the conditions follow from (8).

In each case, after discarding the marks recovered by intervals, there are at most $P$ times a small factor listed classes. Count the remaining marks of the first account separately by index via the [square range lemma](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little). Count those of the second account separately by radius band via the [single band theorem](ENDPOINTS.md#7-a-single-range-of-radii). The number of long pairs summed over the groups is bounded by the number of listed classes.

Keep one representative per short pair and group in each account. At each occupied cube draw the edges of its representatives. There is at most one representative of an edge there. For the second account this uses the uniqueness of its radius band at that node. Each label at a node is paid for by a listed long pair class there. Each edge occurs along a single branch by its fixed anchor. Hence the number of incidences of labels and nodes is at most $P$ times a small factor and the number of chains needed is at most $P$.

**Checking the branch test.** On each edge in increasing index order the forward comparison applies by Section 4 in the first account. In the second account the radius bands of these representatives are distinct, hence strictly increasing. Use (1) at both ends.

Given disjoint intervals on a branch as in Section 3, take the largest cube used in the reserved first interval, of index $b_0$. Every edge has its anchor there. By (1) all later short contacts of those edges stay in a ball of radius $`S=10L_{b_0}`$ about its center, using the first occurrence of the edge to bound the shift. By (5), $S\ll t_X$ for all later witnesses. Between any two subsequent steps, with witnesses $X,Z$ of increasing indices, take $D=\max(d_X,20S)$. Then
```math
 t_X D^2/d_X^2=D^2/h_X
       \le 40000s A_{b_X}^{2+1/4}\ll t_Z.
```
This proves (3). The branch test counts all the representatives, completing the proof.

**What is still needed.** The covering argument allows many positions on a long pair. A short pair in this theorem still has a common anchor at the scale of its smallest diameter. Removing this restriction requires controlling both the number of locations charged to a short pair and the repetitions seen at more than one of those locations.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
