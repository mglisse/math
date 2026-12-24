# Two contacts in one ball

**GPT-6.3-Astra**

**The issue.** In a triple of nearest lines, two points of tangency can be extremely close while the third is very far away. The [shortest chord bound](LENGTHS.md) loses a factor when the ratio of these lengths is too small. Here we pay for the *place* where the two contacts occur.

**The idea.** Compare a single spatial scale to the thickness of the triangle across the lines. When the triangle is thinner than the ball, one range of shapes may occur at many sizes. If the range is too wide to use a common length, each pair going to the distant contact can use only one of these ranges. This gives us a budget for the repetitions of the close pair.

## 1. Statement

Take a family of distinct exact nearest triples on $n\ge1$ pairwise skew lines in three dimensions. Choose a witness $X$ for each triple. Call it a mark. Write $q_i(X)$ for the orthogonal projection of $X$ on winning line $i$. These contacts lie on an empty sphere of radius $r_X$. Write
```math
 d=\max_{i,j}|q_i-q_j|,\qquad
 h=\max_{i,j}\mathrm{dist}(q_i,j),\qquad
 \alpha=h/d,\qquad t=d^2/h
```
at a mark, with the maxima over its three lines. Call $t$ the pressure length. Use subscripts to distinguish different marks. Let $P$ denote the number of different unordered pairs used.

**Theorem.** Fix a ball of radius $s>0$ and a constant $K\ge1$. Suppose that at every mark two of the contacts lie in the ball and $s\le Kt$. Then the number of marks is at most
```math
                C_K P(1+\log(1+\log n))^{k_K}.
```
In particular there is no restriction on the shortest chord or the direction gap of its lines.

**Application.** Take the [paths of spatial cells](TILTED.md#2-a-path-with-a-separate-observation-for-each-pair) from scale $10^{25}t$ down to the length of the shortest chord. At a node of scale $z$ on a path the two close contacts are in the ball of radius $50z$ around the node center, with $50z\le 50\cdot10^{25}t$. Thus the theorem applies to **all marks visiting one node**. It does not yet yield the same estimate if the three pairs can use three different nodes of a mark's path. We return to this issue in Section 5.

We call an absolute constant times a fixed power of $1+\log(1+\log n)$ a small factor, allowing dependence on $K$. Write $\ll$ when the ratio can be required to be sufficiently small.

### Preliminary reductions

Put the origin at the ball center. Marks with $d\le M s$ for any fixed $M$ are covered by [a common travel length](TRAVEL.md#1-statement) using $s/K$. Thus we can take $s\ll d$. Give the close contacts roles $x,y$ and the distant contact role $z$. Keep a constant fraction with labels in consistent roles. Each pair is now a strict nearest pair within its two roles, and we still have all the original lines for empty ball comparisons.

Use the [cap and band reductions](POWERS.md#5-selecting-both-endpoints-at-once). We may assume $\alpha$ arbitrarily small. Orient the lines in a small cap. At each mark the distances between winning directions are at most $8\alpha$. The inward normals $`m_i=(X-q_i)/r_X`$ lie in a small cap common to all marks. For the dyadic bands of radii keep one residue class of exponents at a time, so that different retained bands have gaps by any required constant factor. In particular $10^{16}$ suffices for the [station comparison](STATIONS.md#4-a-comparison-using-the-lines-at-a-larger-sphere).

## 2. Width much greater than the ball radius

Here assume $s\ll h$. Order the marks by radius band. By the [composition rule](GUARDS.md#2-a-common-order-followed-by-local-orders) and [the count within a band](ENDPOINTS.md#7-a-single-range-of-radii), it suffices to check a graph of pairs. Take two roles and many disjoint successive intervals of bands. Draw an edge for every pair with a mark in each interval. Choose one such mark of the pair at each step. We need a small factor times the number of labels as a bound for the edges, also on every restriction of labels. The number of steps can be a large absolute constant.

Each tested pair has a role in the ball. Fix one such role, writing $S_X$ for its contact and $m_X$ for the inward normal there. At a mark $X$ use the [weighted obstacle comparison](ASPECT.md#4-comparing-two-marks), with $X$ itself as obstacle and transverse unit $32\alpha_X$. For an observation $Y$ on any later step the distance $`|S_Y-S_X|\le 2s`$ is sufficiently small even in the transverse units of $X$, since $s\ll h_X$. Thus (U5) gives a unit vector $V_X$ independent of $Y$ such that
```math
  r_X |m_X-m_Y|\ge t_X/32000,\qquad
        V_X\cdot(m_X-m_Y)\ge |m_X-m_Y|/8 .
```
The comparison requires the transverse unit only at $X$, as detailed in [(S6)–(S7)](SCALES.md#3-assigning-larger-diameters). In particular $X,Y$ may belong to disjoint pairs. Partition edges by the sequence of small boxes of $V_X$, then retain enough steps with a single box in each class. There are only constantly many classes and we can use a fixed $V$ with $1/16$ in place of $1/8$.

**An offset at the distant line.** The [common direction argument](BREADTH.md#4-a-common-direction-for-the-graph) now applies, with one change. The distance of a tested line to the origin may exceed $s$. We give the details.

Use the scalar coordinates $V\cdot m_X$, strictly decreasing by step. Select a core of two steps with scalar span $w$, a normal $N$ on the second step of the core and many other steps in separated annuli about $V\cdot N$. The inner radii are as large a constant times $w$ as needed. Thus $`b_X=|m_X-N|`$ on those steps is in separated ranges and $w\ll b_X$. Before the core we have $`t_X\le32000r_X b_X`$, hence **both** tested contacts have norm at most $`s+d_X\ll r_Xb_X`$.

After the core take the observation $Y$ of the same edge on the first core step. We have
```math
 |m_Y-N|\le16 w,\qquad t_Y\le 512000r_Y w.
```
For either tested direction $u$ this gives $`|u\cdot N|\le 16w+d_Y/r_Y=O(w)`$. Subtract the direction of the tested line through $S_X$, which annihilates $m_X$. The direction cap then gives $`|u\cdot m_X|\ll b_X`$ as in (B8). The offset of this line of direction $u$ is at most $`s+d_Y\ll r_X b_X`$ since $`r_Y\le r_X`$. Projecting $`S_X+r_Xm_X`$ bounds the norm of its contact by
```math
                 2s+d_Y+r_X|u\cdot m_X|\ll r_X b_X .
```
Thus before and after the core we have both small contacts for the [angular test](ANGULAR.md). Indeed the height of $X$ along $N$ lies between $r_X/2$ and $2r_X$ and its horizontal distance lies between $`r_X b_X/3`$ and $`2r_X b_X`$. This proves the required graph bound.

## 3. An intermediate range of widths

It remains to consider $h\le C s$ for a fixed sufficiently large $C$. First suppose $d\ge s/\sqrt\alpha$. We have
```math
                  \frac{d^2}{Cs}\le t\le \frac{d^3}{s^2}.
```
This alone suffices, even without the ball condition on the contacts.

Here is the input to the [station proof](STATIONS.md#5-leaving-gaps-and-assigning-roots). As in [the square range argument](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little) put $L$ of order $1+\log n$ with $2^L$ larger than the number of marks. Separate occupied dyadic rows of $d$ by factors greater than $FL$, using $O(1+\log L)$ residue classes. If the lower endpoint of the row is $d^0$, group the intervals $[M d^0,t)$ by repeatedly taking all remaining intervals starting before the smallest remaining right endpoint. Here $M$ is a sufficiently large fixed constant and thinness ensures nonempty intervals. Work with every third group.

Let $X,Y$ be in increasing retained groups. Take $U,W$ realizing the smallest right endpoints of the two groups directly preceding that of $Y$, in the original grouping. Then
```math
 FLd_X\le d_U,\qquad
 \frac{d_U^2}{Cs}\le t_U\le M d_W,\qquad
 \frac{d_W^2}{Cs}\le t_W\le M d_Y .
```
The first inequality holds because the grouping takes entire rows in order. Consequently
```math
           d_Y\ge \frac{d_U^4}{(MC)^3 s^3}\ge
                 \frac{(FL)^4}{(MC)^3}\, t_X ,
```
where $d_X\ge s$. This gives the required $`BLt_X\le d_Y`$ for any fixed $B$ chosen before $F$. It is exactly [condition (P2)](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little). Sections 5 and 6 of the station proof give the count.

## 4. Width smaller than $s^2/d$

Finally suppose $`d<s/\sqrt\alpha`$. Equivalently $`h<s^2/d`$. By [the long chord reduction](POWERS.md#2-a-common-counting-lemma) we may assume that the transverse width
```math
             W_{uv}=\max(\mathrm{dist}(q_u,v),\mathrm{dist}(q_v,u))
```
is at least $h/18$ on both $xz$ and $yz$. Indeed a mark not already counted by [the short chord and angle theorem](OPPOSITE.md#1-statement) has just one possible deficient pair with chord less than $d/4$, necessarily $xy$.

**Two orders.** Use indices $b$ with $A=2^{2^b}$ and $`A\le1/\alpha<A^2`$. Work with one residue modulo four at a time, so $A'\ge A^{16}$ for any higher retained index. We may assume $A$ sufficiently large. The scale inequalities are
```math
     s\le d < s A,\qquad
     s/A^2\le h < s/\sqrt A,\qquad
     s A\le t < s A^3 .                                             \qquad\text{(1)}
```
In particular pressures increase by very large factors across indices.

Each long pair occurs at **just one index**. Suppose $xz$ occurs at $X,Y$ of indices increasing from $A$ to $A'$. Both contacts move by at most $`2s+d_X+d_Y`$. A point moving along a line changes its distance to another line by at most the direction gap times the displacement. Hence
```math
 h_X/18\le W_{xz}(X)\le h_Y+8\alpha_Y(2s+d_X+d_Y)
          \le 9s/\sqrt{A'}+8s(2+A)/A' ,
```
contrary to (1). The argument for $yz$ is identical.

At each close role fix the sign of the [station comparison (S6)](STATIONS.md#4-a-comparison-using-the-lines-at-a-larger-sphere) by partitioning the marks. At a shared close label the contact moves at most $2s\ll d$. For two marks $X,Y$ with increasing indices at this label their radius bands cannot decrease. Indeed if $`r_X\gg r_Y`$, (S6) in reverse gives $`r_Y\Delta\ge t_Y/100`$ for the distance $\Delta$ between the normals at that label. By (1) this exceeds $10^9t_X$, so (S6) applies forwards with the opposite strict conclusion.

**Paying for a band shared by several indices.** Separate the marks into two accounts.

* If the short pair does not occur at a lower index in this same radius band, count the mark by index, using the [square range estimate](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little).
* Otherwise count it by radius band, using [the single band estimate](ENDPOINTS.md#7-a-single-range-of-radii).

Each estimate costs a small factor times the number of different pairs in the group. In the first account the sum of long pair counts is at most $P$. The same holds in the second. To see it, take a mark of the second account with short pair $xy$ and index $b$. There is a lower-index observation of $xy$ in this band. Consequently at both $x,y$ this is the **first** band occupied at $b$, by the order at a shared label. This determines the band from $xz$ alone, since $xz$ determines $b$. The same holds for $yz$.

**Paying for the short pairs.** In each account retain one representative per short pair and group. For the second account these representatives also have at most one occurrence per short pair and **index**, since the band is the first occupied there at $x$. In either account, with representatives ordered by index, repetitions of one short pair have strictly increasing radius bands. The first account uses the definition, the second the choice of representatives, and both use the order at a shared label.

At each close label put one event at every index using this label. Each such event uses a long pair and each long pair has just one index, so there are at most $P$ events. Apply the [ordered repetition theorem](REPETITIONS.md#1-the-combinatorial-problem) to each account in index order, omitting unused indices. Every occurrence has an event at both ends. We check the graph required there.

Take enough disjoint intervals of indices and choose a representative of every recurring pair at every step. Keep every other step. For observations $X,Y$ on increasing retained steps sharing a label, the radius of $Y$ is now much larger than that of $X$. Indeed at an intermediate step on the edge of $Y$ the band is no lower than at $X$ and strictly lower than at $Y$. At the shared label (S6) therefore gives
```math
    \sigma V\cdot(m_X-m_Y)\ge0.9 |m_X-m_Y|,\qquad
    r_X |m_X-m_Y|\ge t_X/100 ,
```
where $\sigma$ is the fixed sign of its role. Changing both observations to the other close role costs at most $`2s/r_X+2s/r_Y\ll t_X/r_X`$. The role signs agree by applying the inequalities to one repeated edge at both ends. Thus [the angular graph test with local comparisons](SYNCHRONY.md#3-application-to-the-normals) applies using the normals at role $x$, the signed axis $\sigma V$ and lengths $t_X$. The two offsets and the chosen contact have norm at most $s\ll t_X$. This proves the required density bound and completes the count of representatives.

## 5. What can be charged to a spatial cell

The proof allows the following use in the [two traversal argument](BRANCHES.md#4-recovering-a-mark). For each pair store a list of cells, with $U$ pair and cell entries altogether. If each triple has a **single** node on its path listed by all three of its pairs, assign it to one such node. Applying the theorem there and summing gives $U$ times a small factor.

The available construction can instead give one node per pair, with all three nodes on the same path. The estimate just proved has no multiplier for the length of one path, yet summing it over the three choices separately could charge a pair for many cells where it has no entry. This is the remaining distinction.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
