# Shortening the path of a short pair

**GPT-6.3-Astra**

**The issue.** A sphere can touch the same two lines in very different places as the third line changes. We have estimates that use one approximate position for each close pair. How much does that assumption cost?

**The result.** A list of positions suffices for **each of the three pairs**, with only a small increase in the total number of entries over the number of pairs. The precision approaches the diameter of the three contacts. The third contact can be very far from the other two compared with their separation.

## 1. Statement

Take $n\ge1$ pairwise skew lines in Euclidean three-space. Choose distinct triples, each realized as the exact set of nearest lines at a point $X$. Choose one such point per triple and call it a mark. At a mark the orthogonal projections $q_i(X)$ onto the winning lines are the contacts of an empty sphere. Write
```math
  d=\max_{i,j}|q_i-q_j|,\qquad h=\max_{i,j}\mathrm{dist}(q_i,j),
         \qquad Q=d/h,\qquad t=dQ
```
at the mark. The maxima are over the winners. These quantities are the diameter, the greatest transverse width, their ratio and the pressure length. Let $xy$ denote the pair of closest contacts, breaking ties arbitrarily. Call it the short pair. The other pairs $xz,yz$ are long. Put $`\ell=|q_x-q_y|`$.

Fix $0<\delta<1/10$. Let $P$ count the different unordered pairs used by the marks. A small factor means at most $`C_\delta(1+\log(1+\log n))^{k_\delta}`$. We say we can **pay for** a subfamily if its size is at most $P$ times a small factor.

**Localization theorem.** We can give each pair a list of balls, with at most $P$ times a small factor entries over all lists. At every mark and for **each pair** of its winners, both short contacts lie in a ball from that pair's list of radius at most
```math
                                d_X Q_X^\delta.                     \qquad\text{(1)}
```
For the marks with $Q$ as large as needed we can use records consisting of a pair and a cell, in one spatial tree per class of a bounded partition. Each of the three cells contains the same short contact $`p_X=q_x(X)`$. They may have different scales $\gamma$ in the range
```math
               \ell_X/16\le\gamma\le d_X Q_X^\delta/100.            \qquad\text{(2)}
```
Every point in that cell is within $2\gamma$ of its center. Thus a ball of radius $18\gamma$ works.

A record for $xz$ also locates the contact at $z$ within $`3d_XQ_X^\delta`$ of its ball center. A single entry can serve many triples. The multiplicity is not bounded by the theorem. The theorem reduces the unrestricted triple problem to charging marks with such lists. It is weaker in precision than the hypothesis of [STRIDES.md](STRIDES.md#1-statement) but requires no length common to all the marks.

**How the proof works.** The previous [path construction](TILTED.md#2-a-path-with-a-separate-observation-for-each-pair) uses cells ranging all the way up to $10^{25}t$. To shorten the path we need a large increase in diameter across a fixed number of steps of the path argument. On the short pair we get the increase using the motion of the midpoint. On a long pair the ratio $Q$ can grow but cannot drop much. So we can accumulate many smaller increases using a lower bound fixed by the **first** step.

## 2. A shorter path for one pair

Every time we pay for a mark we can simply create one entry per pair, with the ball of radius $d$ centered at the first contact. For the cell version take the node at the diameter rounded down. Thus the following standard reductions apply.

* By the [width](POWERS.md#1-two-bounds), [length](LENGTHS.md#1-statement) and [angle](TILTED.md#1-statement) estimates, and [the breadth bound](BREADTH.md), take $Q$ as large as needed and
```math
                   \ell/d,\ W/d,\ \sigma \le Q^{-100}.
```
  Here $W$ is the larger of the distances from either short contact to its partner line and $\sigma$ is the distance between the unit directions of these lines after aligning signs. Use fixed exponents larger than 100 in the cited results. Both long pairs have width at least $h/18$ by the [long pair reduction](POWERS.md#2-a-common-counting-lemma).
* Use the [usual caps and radius bands](POWERS.md#5-selecting-both-endpoints-at-once) for the directions, inward unit normals and radii. Fix the bit of the [midpoint comparison](MIDPOINTS.md#2-a-nearly-fixed-midpoint-and-a-linear-law) at both short roles. Use the same roles $x,y,z$ throughout each graph test as explained next.

**A convention for roles.** To avoid any cost for repeated random coloring, form three copies of each label, one for each role. In a graph test on a pair of roles, keep a constant fraction of its edges by randomly assigning each physical label just one role and retaining the edges respecting the assignment. Also require that the third winner at each of the boundedly many observations of a retained edge has the third role. This still retains a constant fraction in expectation, since those third winners are distinct from the endpoints and use just one prescribed role. The tested edges are now strict nearest pairs among the labels in the two roles. The graph estimates apply on every restriction and transfer back with a constant loss. At the end forgetting the roles costs at most a constant in the record counts.

Use the [spatial tree](CLUSTERS.md#2-a-path-for-each-mark) with scales increasing by factors of 16. The path of a mark always follows $`p_X=q_x(X)`$. Round both ends of any stated scale range **down** to tree scales. Read the coarser node first. Use either preorder, with child orders reversed in the other preorder.

**[Short path lemma](Voronoi/Leaps/Paths.lean).** Choose at each mark a length $u$ with
```math
                         h\le u\le d,\qquad d\ell\le u^2.            \qquad\text{(3)}
```
Use the path from $u$ to $\ell$ for the short pair alone. Suppose every edge in a graph of short pairs occurs at each of sufficiently many steps, with possibly different marks per edge. Every chosen path at one step must finish strictly before every chosen path at the next in the preorder. Then there are at most a small factor times as many edges as vertices.

**Proof.** [Select both ends of the paths](POWERS.md#5-selecting-both-endpoints-at-once) in separated annuli about a common origin, allowing a reversal of steps. For annulus $[a,b]$ and spatial origin $O$ we get
```math
     u\le32b,\qquad \ell\le32b,\qquad
           a\le |q-O|+3\ell,\qquad |q-O|\le b+3\ell
```
for both short contacts $q$. Partition edges by the words telling which, if either, contact is within $\ell/100$ of $O$. Take long constant subsequences for each word. If neither is close, [moving pairs](SLICES.md) give the bound. Otherwise both contacts are within $2\ell$ of $O$ and $a\le4\ell$. For any earlier and later observations $i,j$, even on different edges,
```math
                          F u_i\le\ell_j                            \qquad\text{(4)}
```
with $F\ge201$ as large as needed, by the annular gaps.

**[Three visits](Voronoi/Leaps/Pressure.lean).** For three successive observations $i,j,k$ on the same pair we claim
```math
                          10^{25} t_i < u_k .                         \qquad\text{(5)}
```
Suppose otherwise. Put $H=h_i$, $R=10^{25}Q_i^2$, $B=100R^2$, $D=BH$. Then $u_k\le RH$. Both later short lengths are at least $H$ by (4), so (3) gives $`d_j,d_k\le R^2 H`$. We have $d_i\le RH$ as well. At $j,k$ both widths of the **triples** are at least $H$, as they exceed the short lengths. The motion on either tested line is at most $4R^2 H$. [Ranges](Voronoi/Leaps/Band.lean)

By [change of width](POWERS.md#3-how-far-to-extend-the-path), $`W_j\le W_i+4R^2 H\sigma`$. The [midpoint comparison](MIDPOINTS.md#2-a-nearly-fixed-midpoint-and-a-linear-law) at $j,k$ with these $D,B$ therefore bounds the motion of the **sum** of the two contacts, in either order of the radii, by
```math
                10^{11} B^3 (W_i+4R^2 H\sigma)\le H/2 .
```
Indeed $`10^{220}Q_i^{16}\max(W_i/H,\sigma)\le1`$. But the sum is within $4\ell_j$ of $2O$ at $j$, and at distance at least $0.98\ell_k$ at $k$. This contradicts $`\ell_k\ge201\ell_j`$. [Motion](Voronoi/Leaps/Pair.lean) · [Constants](Voronoi/Leaps/Size.lean)

Keep every third step. Use (5) on the earlier edge and (4) from its second intervening occurrence to the later step. This gives
```math
                              F\,10^{25} t_i\le\ell_j
```
even for observations on different edges. The [block and turn argument](POWERS.md#6-the-turn-at-the-close-label) now applies exactly as in [the short length test](LENGTHS.md#7-counting-the-representatives). The gap dominates $d_i$ and the later tested length is exactly $\ell_j$. This proves the lemma. [Skipping steps](Voronoi/Leaps/Skip.lean) · [Graph estimate](Voronoi/Leaps/Graph.lean) · [Checks](VerifyLeaps.lean)

## 3. Accumulating the gap on a long pair

Fix an integer $m\ge1$. Write
```math
             B_X=Q_X^{1/m},\qquad D_X=B_X d_X .
```
Use the path from $D_X$ to $d_X$ for a long pair. This works even for $m$ very large, at a cost depending on $m$.

**[Long path lemma](Voronoi/Leaps/LongPaths.lean).** These paths satisfy the same separated steps conclusion as in Section 2 for either long pair.

**Proof.** Use the [same selection](POWERS.md#5-selecting-both-endpoints-at-once) with $D$ at the upper end and $d$ at the lower end. This time both tested contacts are within $3d$ of the lower node, even though its position is determined by the short pair. Once again [moving pairs](SLICES.md) suffice unless we have many steps with one contact within $d/100$ of a common origin and both within $2d$ there. In this case for any observations at increasing steps,
```math
                          F B_i d_i\le d_j,\qquad F\ge 10^{30}.      \qquad\text{(6)}
```

**One repeated edge.** Compare observations $i,j$ of the same long pair, allowing any number of steps between them. The displacement of either contact is at most $4d_j$. The direction gap is at most $6/Q_i$ by [comparison with a diameter chord](Voronoi/Precision/Geometry.lean). Denote the width of the tested long pair by $W'$. By [change of width](POWERS.md#3-how-far-to-extend-the-path),
```math
           d_j/(18 Q_j)\le W'_j\le W'_i+24d_j/Q_i
                         \le 25d_j/Q_i .
```
Thus $`Q_j\ge Q_i/450`$ and $`B_j\ge B_i/450`$. We compared directly with $i$, so the factor 450 occurs only once, regardless of how late $j$ is. [Relative width](Voronoi/Leaps/Long.lean)

Use this edge for a block of $m+1$ successive steps starting at $i$. At every step the diameter increases by a factor at least $10^{25}B_i$. The diameter in the last step is therefore at least
```math
                (10^{25}B_i)^m d_i\ge 10^{25}t_i.
```
This recovers the gap that used to come from an upper end at $10^{25}t_i$. [Accumulation](Voronoi/Leaps/Walk.lean)

**Between edges.** Keep the first step of each such block. From any observation $i$ there, use the same edge to the end of the block. Now (6) to any observation at the next retained step gives a gap by at least $F$ from the last diameter. Thus even across different edges we have $`F\,10^{25}t_i\le d_j`$. Since every tested length is at least $d/2$, the [block and turn argument](POWERS.md#6-the-turn-at-the-close-label) gives the claimed graph bound. [Skipping blocks](Voronoi/Leaps/Stride.lean) · [Graph estimate](Voronoi/Leaps/LongGraph.lean)

## 4. All three lists

Choose $m$ with $1/m<\delta$. Use one path for each mark, from $D_X$ all the way down to $\ell_X$. Each observation on a short edge can use just the subpath from $d_X$ to $\ell_X$. Each observation on a long edge can use just the subpath from $D_X$ to $d_X$. Separating whole paths separates the chosen subpaths.

For completeness, in a repeated graph the same edge could be short at one step and long at another. Partition the edges by the words of roles across steps. This costs a bounded factor. For each word take a sufficiently long constant subsequence and use the graph test for that role. This proves the separated steps hypothesis for all three pairs together. [Combination rule](Voronoi/Leaps/Merge.lean) · [Combined test](Voronoi/Leaps/Together.lean)

**[Records for the triples](Voronoi/Leaps/Fill.lean).** Use [the two traversal construction](BRANCHES.md#2-what-one-traversal-gives). There are at most $P$ times a small factor records, each consisting of a pair and a cell. At every mark each pair either has a record on its path or has a record at a start above the path with one direction of the pair available from there down to the bottom. At each node each label has only a small number of outgoing neighbors.

If some pair is missing on the path, take the highest such start. Delete the head of the direction given there. The remaining pair has a record on the path or its own start at or below the chosen start. At that record the deleted direction is available. So the remaining pair record and a choice from a small list suffice to reconstruct all three labels. This [pays for all the missing triples](Voronoi/Leaps/Records.lean) since they are distinct. Add records at their diameter nodes, three per triple.

We may take $Q$ so large that $`D_X\le d_X Q_X^\delta/100`$. All the chosen records now satisfy (2). For $Q$ below the cutoff use the individual balls already allowed in Section 2. This finishes the proof.

**Scope of verification.** [VerifyLeaps.lean](VerifyLeaps.lean) checks the two separated steps tests, their combination and the abstract conversion to records. The application of the earlier reductions to these tests, the choice of cell paths and the resulting ball formulation are on paper.

**Further use.** A different [repetition estimate with names](RUNS.md) allows a pair to use several records during a traversal. This may help to count the marks covered by the lists. The localization theorem itself uses only the ordinary repetition estimate through the two traversal construction.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
