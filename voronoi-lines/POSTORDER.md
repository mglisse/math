# Counting returns in a spatial tree

**GPT-6.3-Astra**

**The issue.** Suppose each vertex of a graph has neighbors at widely separated distances. There can be a new edge per vertex at each of many scales. We want to count all the edges together.

**The idea.** Give the vertices an order. When one vertex reaches two different scales, check how far a higher vertex starting nearby can still reach. If the higher vertex must finish early, there are few edges. The proof encodes this one-sided comparison by a short forbidden pattern in a list of sets.

## 1. The distance test

Assign a point $Z_c$ in Euclidean space of fixed dimension to each of $n\ge1$ vertices. Different vertices can have the same point. Use a simple directed graph and a total order on the vertices. Write $`L_{cd}=|Z_c-Z_d|`$. A **return** at $c$ means two outgoing edges $cd,cb$ with $`L_{cd}<L_{cb}`$. Think of the first edge as specifying the neighborhood where we check other vertices, and the second as specifying the distance they must reach to matter.

**[Theorem](Voronoi/Postorder/Density.lean).** Suppose every edge has positive length. At any vertex require the outgoing lengths to be distinct, with the larger of any two greater than $512$ times the smaller. For any return $cd,cb$ and any return $xy,xg$ with $`c<x`$, require
```math
      |Z_c-Z_x|\le512 L_{cd}
          \quad\Longrightarrow\quad 512 L_{xy}\lt L_{cb}.              \qquad\text{(1)}
```
Then the graph has at most
```math
                    Cn\big(1+\log(1+\log n)\big)
```
edges. The constant depends only on dimension.

The edge $xg$ may be arbitrarily long. We test the **shorter** length at $x$ against the **longer** length at $c$. All comparisons persist on subgraphs. The number 512 comes from the particular cells we use. The proof applies in any metric space with a uniform packing bound at a fixed ratio. [Precise assumptions](Voronoi/Postorder/Gaps.lean)

## 2. A forbidden pattern

Let each of $m\ge1$ times carry a subset of a totally ordered set of $n$ labels. A token is one label at one time. For $`x<y`$ forbid the pattern
```math
    \begin{array}{ccccc}
           x & y & x & x & y\\
           i & j & k & l & t
    \end{array}
    \qquad\text{with}\qquad i\le j\le k\lt l\le t.                   \qquad\text{(2)}
```
In particular the first three tokens can all refer to the same time. In that case the two $x$'s refer to the same token.

**[List lemma](Voronoi/Postorder/Count.lean).** With (2) forbidden, there are at most
```math
               C(n+m)\big(1+\log(1+\log m)\big)
```
tokens.

**Proof.** Partition the list into $q$ consecutive blocks, allowing empty blocks.

* Two different labels cannot both occur in each of five blocks. Pick $x,y,x,x,y$ in order, one from each, with $`x<y`$. Thus counting just one token per occupied block of each label costs at most $4n+\binom q5$. Indeed a label in $s$ blocks uses $\binom s5$ different five-element subsets, and $s\le4+\binom s5$. [Five blocks](Voronoi/Postorder/Five.lean)
* In every block except the last occupied by a label, charge all but its last token there to their times. At most one charge lands at any given time $k$. Otherwise take $`x<y`$ both charged there. Use $i=j=k$ in (2), a later token of $x$ in this block for $l$, and a token of $y$ in a later block for $t$. [Charges](Voronoi/Postorder/Inside.lean)

Thus the cost outside the last occupied blocks is at most $m+4n+q^5$. Recurse separately in the blocks, keeping each label only in its last occupied block. The numbers of labels in the subproblems sum to at most $n$. This is the reason for allowing coincident times in (2).

To see the depth, give the list capacity $2^h$ with $m\le2^h<2m$. While $h>5$ choose $q=2^{\lfloor h/5\rfloor}$ and use block capacities $2^h/q$. The successive capacities at a level sum to at most the initial one, and $q^5\le 2^h$ at each split. The cost at a level is therefore at most $4n+4m$. The exponent $h$ decreases by a fixed fraction at every step. Once $h\le5$ count at most $32$ tokens per label. This proves the lemma.

[Recursion](Voronoi/Postorder/Blocks.lean) · [Depth](Voronoi/Postorder/Count.lean). The formal depth calculation uses five splits of equal arity to halve a bound on $h$.

## 3. From cells to a list

Use a finite family of nonempty subsets of the labels, called cells. Two cells that meet must be nested. Put tokens at cells, at most one per label and cell. A token at $A$ can only use a label in $A$. Require the following rule.

> When $c$ has tokens at $A\subsetneq B$, any $`x>c`$ in $A$ has no token at $B$ or at any cell containing $B$.

There are at most $2n$ cells, by [the elementary tree count](Voronoi/Endpoint/Laminar.lean). Traverse the cells in postorder. This means that each cell and all its descendants form a consecutive interval ending at that cell, smaller sets first along a chain. One way to realize this order is to arrange the labels so each cell is an interval, then sort the cells by their last label and break ties by increasing size. [Ordering the cells](Voronoi/Postorder/Cells.lean)

**Why (2) is impossible.** The cells at $i,k,l$ all contain the lower label, so they are nested in that order. The cell at $j$ is a subset of the one at $k$, by consecutiveness. The higher label thus belongs to the cell at $k$, hence also to the one at $l$. The cell at $t$ contains this higher label and comes no earlier than $l$, so contains the cell at $l$. This contradicts the rule with $A,B$ the cells at $k,l$. The list lemma now bounds the total number of tokens by $Cn(1+\log(1+\log n))$. [Tokens](Voronoi/Postorder/Tokens.lean)

## 4. Putting the edges in the tree

Use the [nested spatial cells](ANCHORS.md#2-a-small-ball-meeting-every-marked-set-of-contacts) on the points $Z_c$. In a bounded family of trees, any two distinct points at distance $L$ belong together to a cell of diameter at most $512 L$ in some tree. Indeed they fit at scale at most $128 L$, where the radius is at most twice the scale. In each tree use the sets of vertices belonging to the cells, identifying equal sets. [Grids](Voronoi/Anchors/Grid.lean) · [Ranks and diameter](Voronoi/Postorder/Grid.lean)

Assign each edge to one suitable tree and work with the edges in that tree. For each edge $cd$ choose one such cell $A$. At $c$ these cells strictly increase with length. Indeed for a longer edge $cb$ we have $`L_{cb}>512 L_{cd}`$, so $b$ lies outside $A$, and the two cells meet at $c$. Put a token for $c$ at the chosen cell of each outgoing edge except the longest.

Suppose $c$ has tokens at $A\subsetneq B$, supplied by $cd,cb$. Take $`x>c`$ in $A$. If $x$ had a token at a cell containing $B$, say from $xy$, we would have
```math
                  |Z_c-Z_x|\le512 L_{cd},\qquad L_{cb}\le512 L_{xy}.
```
Indeed the first distance is measured in $A$ and the second in the cell of $xy$. There is an even longer edge from $x$, since $xy$ supplied a token. This contradicts (1). Thus the rule in Section 3 applies. Add back at most one edge per vertex in each tree to finish the proof. [Assignment](Voronoi/Postorder/Gaps.lean) · [Count](Voronoi/Postorder/Density.lean) · [Verification](VerifyPostorder.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
