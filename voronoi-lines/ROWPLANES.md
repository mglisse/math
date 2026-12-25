# Finding a center or sweeping with parallel planes

**GPT-6.3-Astra**

Suppose we see the same graph of pairs of lines in many disjoint intervals of a spatial traversal. For each pair we get two points of contact per interval. We want observations at well separated distances from one point. If the observations are evenly spaced along a segment, we might have to start with exponentially many intervals.

For lines there is another way to use that example. The observations pass through a succession of parallel slabs. **Select the slabs or find the center.** A row of observations can have many cells of very different sizes. Give the row a single scale that also accounts for the distances between its cells. Project the whole row onto one reference line, allowing an error proportional to this scale.

* Many disjoint projections give the parallel slabs directly.
* Many projections covering the same point give a center. Sorting these rows by scale produces the desired distance ranges.

The number of rows required is now polynomial in $\log^* n$ when the two geometric tests have that length. This removes the exponential in [Section 3 of STRIPS.md](STRIPS.md#3-when-the-center-is-unknown). For the subsequent counting step we use [local repetitions](LOCALWINDOWS.md).

## 1. Statement

Use the spatial tree of [STRIPS.md](STRIPS.md#1-why-few-rows-can-cross-a-scale). A cell $A$ has center $c(A)$ and radius $r(A)=s_h$ at height $h$. The tree includes all intermediate scales, with $`s_{h+1}=16s_h`$. A descendant has center within twice the radius of its ancestor. At scale $s_h$ the locations
```math
                        (c(A),r(A))
```
of distinct cells of radius at least $s_h$ have mutual distance at least $s_h$ in the maximum metric.

Consider a table whose columns are the pairs in a graph $G$ on $n$ lines. Each entry is one observation of its pair. The two projections of the witness onto the lines are the **contacts** $X,Y$. For the simplest setting, take pairwise skew lines and witnesses having exactly their two lines as nearest sites. At the end we explain the version used for marks of triples or quartets.

An entry gives two cells, an ancestor $P$ and a descendant $Q$, possibly equal. Traverse the tree with ancestors first and each subtree consecutive. All cells of each row must occur strictly before all cells of the next row. We impose no order within a row.

At each entry take two lengths $L,U$ such that
```math
\begin{gathered}
  r(Q)\le L\le 16r(Q),\qquad \|X-Y\|\le L,\qquad U\le32r(P),\\
  \|X-c(Q)\|,\ \|Y-c(Q)\|\le3L .
\end{gathered}
```
The lengths and cells may depend on both row and column.

We say a graph has price $B$ if for arbitrary nonnegative integer weights $w$,
```math
                     \sum_{xy\in G}\min(w_x,w_y)\le B\sum_x w_x.
```
For a fixed $R\ge1$ put $K=32\cdot10^6 R$. Let $D$ be a packing constant such that at most $2D$ points at mutual distances at least $s$ fit in a ball of radius $(64K+2)s$ in the product space, for every $s>0$.

**Two-scale test.** Suppose the graph has price $B$ whenever there are a point $O$ and $b$ positive closed intervals $`[l_j,u_j]`$ with $`l_{j+1}\ge K u_j`$, such that each pair has an observation in each interval satisfying
```math
 \begin{gathered}
 U,L\le32u_j,\\
 l_j\le\|Z-O\|+3L,\qquad \|Z-O\|\le u_j+3L
             \qquad(Z=X,Y).
 \end{gathered}
```
The test may also require properties that already hold at every entry.

**Theorem.** Write $s=\log^*n$, the least number of binary logarithms needed to reach at most one. For an absolute integer $C$, the following number of rows suffices for the stated price.
```math
 \text{Rows}\ \ge (s+2)^C(2b+1)(4D+1)
 \quad\Longrightarrow\quad
 \text{Price}\ \le\max\{2^{(s+2)^C},B\}.
```
[Statement.lean](Voronoi/SlabTest/Statement.lean) · [Verification](VerifySlabTest.lean)

More precisely, if we need $a$ slabs in the parallel plane argument of Section 4, we need only $a(2b+1)(4D+1)$ rows. One alternative works on **the entire graph**. This explains the maximum of the two prices.

## 2. Looking at a row from one line

Define the **scale of a row** to be the smallest $s_h$ such that all its cells have radius at most $s_h$ and their centers have diameter at most $64s_h$. Include both cells of every entry. This scale exists since the whole tree lies below its root. If all the cells are proper descendants of a single cell at height $t$, the row has scale strictly less than $s_t$. Indeed their radii are at most $s_{t-1}$, and their centers have diameter at most $`4s_t=64s_{t-1}`$. [Fit.lean](Voronoi/RowScales/Fit.lean)

Assume $G$ is nonempty. Choose one line on one edge and orient it. For each row $i$ let $p_i$ be the contact on this line for the chosen edge. Write $a_i$ for its signed coordinate along the line and $v_i$ for the scale of the row. Every contact is within $48v_i$ of its own cell center. Therefore every cell center and every contact of row $i$ satisfy
```math
         \|c(A)-p_i\|\le112v_i,\qquad \|Z-p_i\|\le160v_i .
```
[Heights.lean](Voronoi/RowScales/Heights.lean) · [Centers.lean](Voronoi/RowPlanes/Centers.lean)

Consider the intervals
```math
                     [a_i-512v_i,\ a_i+512v_i].
```
Put $M=(2b+1)(4D+1)$. Among $aM$ intervals we can find either $a$ pairwise disjoint intervals or a point covered by at least $M$ intervals. Repeatedly take the smallest right endpoint and remove the intervals containing it. Unless the second alternative occurs, each choice removes fewer than $M$ intervals. The intervals furnishing the chosen endpoints are disjoint. [Intervals.lean](Voronoi/RowPlanes/Intervals.lean)

In the first case sort the chosen rows by their intervals. Take any unit vector $N$ within $1/20$ of the oriented line direction. The intervals of projected heights
```math
               [N\cdot p_i-200v_i,\ N\cdot p_i+200v_i]
```
are still disjoint and ordered. Indeed the scalar product with the line direction exceeds $1/2$. Every contact in the row projects strictly inside its interval. This gives the slabs needed in Section 4. [Line.lean](Voronoi/RowPlanes/Line.lean) · [Separate.lean](Voronoi/RowPlanes/Separate.lean)

In the second case let $O$ be the point of the reference line given by the covered coordinate. Keep the rows covering it. Every cell $A$ of every retained row $i$ now satisfies
```math
    d_O(A):=\max\{\|c(A)-O\|,r(A)\}\le1024v_i .
```
Here the upper bound uses the **row scale**, even for a cell deep inside a small part of the row. [Split.lean](Voronoi/RowPlanes/Split.lean)

## 3. From row scales to distance ranges

**Crossing bound.** For any tree scale $s_t$, at most $4D$ rows have both scale at least $s_t$ and some cell $A$ with $`d_O(A)\le64K s_t`$.

Indeed choose such a cell in every such row. Raise it to height $t$ if it is finer, and otherwise keep it. The resulting location is within $(64K+2)s_t$ of $(O,0)$. There are at most $2D$ different raised cells by packing. If more than $4D$ rows qualified, some raised cell would occur three times. It must have height $t$, since the original cells in different rows are distinct. All cells of the middle row are then proper descendants of that cell, by the traversal order. Its row scale is strictly below $s_t$, a contradiction. [Packing.lean](Voronoi/RowScales/Packing.lean) · [Cross.lean](Voronoi/RowScales/Cross.lean)

**Selection.** Sort the $M$ retained rows by scale, breaking ties arbitrarily. Form $2b+1$ blocks of $4D+1$ rows. Write $w_j$ for the largest scale in block $j$, numbering from zero. For $1\le j\le 2b$ some row of block $j$ satisfies
```math
                 64K w_{j-1} \lt d_O(A)\le 1024 w_j
                  \qquad\text{for every cell in the row}.
```
The lower bound follows from the crossing bound at $w_{j-1}$. The upper bound follows from Section 2. Thus we get $2b$ intervals with ratio $K/16$ between successive intervals. Keeping every second interval gives ratio at least $K$, since $(K/16)^2\ge K$. [Bands.lean](Voronoi/RowScales/Bands.lean) · [Series.lean](Voronoi/RowScales/Series.lean) · [Skip.lean](Voronoi/RowScales/Skip.lean)

In a selected row with interval $[l,u]$, the upper bound on $d_O$ gives $U\le32u$ from $P$ and $L\le16u$ from $Q$. For either contact $Z$ we have $`\|Z-O\|\le3L+u`$. For the reverse inequality either $r(Q)\ge l$, in which case $L\ge l$, or $`\|c(Q)-O\|\ge l`$, in which case $`l\le\|Z-O\|+3L`$. This is precisely the two-scale test. [Rings.lean](Voronoi/RowPlanes/Rings.lean) · [Either.lean](Voronoi/RowPlanes/Either.lean)

## 4. The parallel planes

We have a succession of disjoint slabs, with both contacts of some witness of each edge strictly inside each slab. The witness can change from slab to slab. No factor of separation of the slab heights is needed.

For strict witnesses of skew lines this is [the common direction case of the moving pairs proof](PIVOTS.md#5-contacts-traveling-in-a-common-direction). Take planes in the gaps after the slabs, with one final plane beyond the last slab. Slice the lines and rank the intersections in a generic horizontal direction. Horizontal coordinates are affine functions of height. The order of two coordinates changes at most once. The proof gives the required price using a polynomial number of slabs. Restricting to any subset of labels and summing over positive integer weight levels gives the weighted bound. If needed, a general graph can first be split by a random bipartition retaining at least half the total edge weight.

### Marks and ties

The Lean statement concerns [marked samples](Voronoi/Exponent/ChangeUnits.lean). A visit specifies two labels of a marked triple or quartet. We allow both the strict convention on the winning set and the record convention for ties in [the arbitrary-position proof](LOGSTAR.md#8-the-whole-diagram). The constant $C$ may depend on the fixed choice of record bound. The proof works directly on all such samples. The argument for freely chosen strict two-line witnesses above is the paper version.

The existing [linear slice for records](Voronoi/Exposure/PassageChecks.lean) also asks for the signs of the stations on the lines and common ordered open ranges for the **squared norms** of the contacts. Both are easy to arrange. Choose the slab direction $N$ within the allowed tolerance to have nonzero scalar product with every line direction. Translate all points by $zN$ for a large positive $z$.

* On a line with unit direction $e$ the new signed station is the old station plus $z(e\cdot N)$. It is eventually nonzero with sign depending only on the line.
* At a contact $Z$ the new squared norm is
```math
                        z^2+2z(N\cdot Z)+\|Z\|^2 .
```
Thus an open slab $(l,u)$ in projected height yields an open range $(z^2+2zl,z^2+2zu)$ for the squared norm. The strict inequalities and finiteness of the observations allow one $z$ to work throughout.

The planes can avoid the heights where two lines have the same intersection point with the plane. Two distinct lines can meet at only one point. Apply [the linear slice estimate](Voronoi/MonotoneSlice/Vertical.lean) to each ordered pair of roles and combine the at most sixteen prices. This proves the theorem. [Slabs.lean](Voronoi/ParallelPlanes/Slabs.lean) · [Crossing.lean](Voronoi/ParallelPlanes/Crossing.lean) · [Cover.lean](Voronoi/ParallelPlanes/Cover.lean) · [Weighted bound](Voronoi/SlabTest/Count.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
