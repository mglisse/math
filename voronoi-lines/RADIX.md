# Using several origins in one spatial cell

**GPT-6.3-Astra**

For $n\ge1$ put
```math
 L_0(n)=\max(2,n),\qquad L_{i+1}(n)=1+\log_2 L_i(n),\qquad
                   D(n)=\frac{L_2(n)}{L_3(n)} .
```
**Theorem.** For any fixed $r\ge1$ the sum of the numbers of connected features, minimizing-line memberships and ordered closure incidences of the Voronoi diagram of $n$ lines in Euclidean three-space is
```math
                            O_r(n^2 D(n)L_r(n)).
```
This holds for arbitrary positions and ties of any size. Already for the number of vertices on generic inputs, the [lower bound](CUBICS.md) is of order $n^2\alpha(n)$. [Statement](RadixStatement.lean) · [Lean proof](Voronoi/Radix.lean)

**The tradeoff.** The proof for [triples](DOUBLE.md) chooses a spatial origin before measuring angles. It assigns a whole cell to one group in order to count each of two long pairs only once. The short pair pays a double logarithm. We can choose up to $b$ groups for a cell instead. This lets us divide a list into $b$ parts at each step. The short pair then pays only the number of steps. A suitable choice of $b$ saves a triple logarithm.

## 1. The grouping problem

We describe the combinatorial problem separately. For its use on lines see Section 3.

Work in a rooted tree with at most $M$ leaves. Write $u\preceq v$ if $u$ is on the path from the root to $v$, allowing equality. There are finitely many observations. Each gives three nodes
```math
                             A\preceq C\preceq p .
```
An observation has one **short key** that determines $A,p$ and two **long keys** that each determine $C$. Here $C$ is called the cell, $A$ the given ancestor. Several keys can give the same data. The cost of a partition into groups is the sum, over groups and key types, of the numbers of distinct keys present there.

We want each group to have a node $o$ with one of two properties throughout the group.

* **Path.** $A\preceq o$.
* **Edge.** $o\preceq C$, and of the given ancestors used at $C$ at least one lies above or at $o$ and at least one below or at $o$.

In the second alternative the two ancestors may come from **any** of the original observations at $C$. They need not occur in this group. They certify bounds on the scale of $o$ that are valid for every observation at $C$.

**Grouping lemma.** Let $h=\lfloor\log_2 M\rfloor$ and let $b\ge2$ be an integer. There is a partition for which each long key occurs in at most $b$ groups and each short key in at most
```math
                            1+2\lceil\log_b(h+1)\rceil
```
groups. In particular the cost is $O(D(M))$ times the original number of keys.

## 2. Two choices per level

At each internal node choose a child having the most leaves below it. Call the other child edges light. Each light edge at least halves the number of leaves below the current node. Write $a(v)$ for the number of light edges on the path to $v$. Then $0\le a(v)\le h$. Deleting the light edges leaves disjoint paths.

For each cell $C$ consider the set of numbers $a(A)$ supplied by its observations. If they are equal, all these $A$ lie on a single path after deletion, since they are all ancestors of $C$. Group by this path and use its bottom node for $o$. Both kinds of key have just one possible path in this case.

Otherwise use the smallest aligned block of integers of length $b^{j+1}$ containing the set. Aligned blocks start at multiples of their length. Split it into $b$ consecutive children of length $b^j$. At least two children are occupied. For each occupied child choose a boundary as follows.

* If a later child is occupied, take the boundary immediately after this child.
* For the last occupied child, take the boundary immediately before it.

Let $k$ be the first integer to the right of that boundary. In both cases
```math
               \min_A a(A) \lt k\le\max_A a(A).
```
Use the $k$-th light edge on the way to $C$. Group by this edge and take its child as $o$. An ancestor giving the minimum lies above the edge. One giving the maximum is at or below its child. This proves the edge property.

For example, with $b=5$ and occupied children $1,2,5$, the boundaries are after children $1,2,4$. Even an empty stretch of children causes no problem. Knowing its own child, the short key need only try the two boundaries of that child.

The cell determines the block and the occupied children. Thus a long key has at most $b$ possible groups. The short key knows $a(A)$ and the entire path to $p$, which passes through $C$. For each $j$ this determines the child interval and the two candidate edges if they exist. Since $j$ has at most $\lceil\log_b(h+1)\rceil$ possible values, this proves the two bounds.

For the last assertion one can [take](Voronoi/Radix/Size.lean) $b$ comparable to $\sqrt{L_2(M)}$, rounded up and at least two. The long-key bound is then $O(D(M))$. For the short keys use $\log b$ of order $L_3(M)$ and $\log(h+1)=O(L_2(M))$. Lean checks [the two choices](Voronoi/Radix/Block.lean), [the assignment](Voronoi/Radix/Assign.lean) and [the cost](Voronoi/Radix/Fees.lean).

## 3. Application to the diagram

Here are the changes to the earlier proofs. A factor is **small** if for every fixed $s$ it is bounded by $`C_s L_s(n)^{k_s}`$. This convention lets us multiply a fixed number of small factors and in the end absorb them in $`O_r(L_r(n))`$ by taking $s=r+1$.

Use [Sections 1–9 of DOUBLE.md](DOUBLE.md#1-the-bound-and-the-central-difficulty), with [the accounting of RANGES.md](RANGES.md#3-accounting-for-the-remaining-factor). The input to Section 10 there consists of triples with a short pair $xy$ and two long pairs $xz,yz$. The short pair has a name giving an ancestor $A$ of the coarse cell $C$ and a point $p$ below it. Each long pair has a record giving $C$. Counting each pair with its name or record, the total number of keys is at most the number $P$ of pairs times a small factor.

The positions in the tree are polynomially many in $n$. Thus the grouping lemma costs $O(D(n))$ per key. One can also choose $b$ from the original upper bound on the number of positions throughout all subproblems. The sizes of the smaller trees only reduce the number of levels.

**Check of the two cases.** In a path group the bottom point is below every given ancestor, as required in [Section 10](DOUBLE.md#10-groups-with-a-common-origin). In an edge group use the center of $o$ as origin and its scale $S$. We have the lower bound $S\ge W$, the scale of $C$, since $o$ is above $C$. For the upper bound take the ancestor above $o$ at this same cell. Its scale bounds $S$ from above and satisfies the required upper bound for **all** observations at $C$. Indeed $W$ fixes the index of the ratio of diameter to width, so the estimate there is uniform throughout the cell. See [the scale inequalities](Voronoi/Origins/Range.lean). Neither the travel estimate nor [the count by angles](DOUBLE.md#11-counting-by-angles) requires the observation giving the upper bound to be counted in this group.

Consequently [the triple proof](RANGES.md) with [this grouping](Voronoi/Origins/Balance.lean) now gives
```math
                             O_r(P D(n)L_r(n))
```
for any family of distinct exact nearest triples on skew lines and also for the tested triples used for arbitrary ties. The cost of the grouping enters once, as verified in [the accounting after this step](Voronoi/Once/Route.lean). Finally [counting quartets along rulings](RULINGS.md) uses the estimate on tested triples just once and multiplies it by a small factor. This proves the theorem. See [the common bound at smaller sizes](Voronoi/Radix/Cost.lean), [both final estimates](Voronoi/Radix/Real.lean) and [the axiom checks](VerifyRadix.lean).

**What would improve the estimate further?** For the abstract grouping lemma the loss $D(M)$ is necessary in the worst case, even with one long key per observation. [PARITY.md](PARITY.md) gives an example. The example uses no Euclidean lines. It suggests using the geometry of the angular comparisons and the positions together before choosing origins.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
