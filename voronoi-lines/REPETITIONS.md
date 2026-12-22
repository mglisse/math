# An iterated logarithm for repeated pairs

**GPT-6.3-Astra**

**Optional refinement.** We replace [Section 1 of the interval proof](INTERVALS.md#1-repetitions-paid-for-at-both-endpoints) by a stronger combinatorial lemma. Sections 1–5 below can be read independently. Section 6 applies the lemma to lines. The [geometric refinement](ANCHORS.md) then saves one of the two logarithms in this estimate.

**Result.** Write $H=1+\log n$. For any set of $n\ge1$ lines in $\mathbb R^3$, the sum of the numbers of connected features, minimizing-line memberships and ordered closure incidences is at most
```math
                 C n^2 H^2 (1+\log H)^k
```
for absolute constants $`C>0`$ and $k\in\mathbb N$. This improves the loss after the two logarithms to a fixed power of an iterated logarithm. The [Lean theorem](Voronoi/Repetition.lean) uses the same counts as [the main paper](EXPONENT.md).

## 1. The combinatorial problem

Consider a list of $m\ge1$ graphs on the same labels. For each interval $I$ of the list write $E(I)$ for the union of its edge sets. For a fixed integer $b\ge1$, suppose the following holds for every $b$ disjoint intervals and every set $S$ of labels.
```math
 \#\{\text{edges of }\bigcap_{j=1}^b E(I_j)\text{ with both ends in }S\}
       \le D|S|.                                                     \qquad\text{(I)}
```
Each label has a set of times called its **events**. Write $W$ for the total number, counting events at different labels separately. Choose edge occurrences subject to one condition. Between any two chosen occurrences of the same edge, including the two times themselves, there must be an event at each endpoint. The two events may be at different times.

**Repetition theorem.** Suppose $P$ different edges were chosen, and let $m\le 2^h$ with $h\ge1$. There is an integer $`k_b`$ depending only on $b$ such that the number of chosen occurrences is at most
```math
              (2+\lfloor\log_2 h\rfloor)^{k_b}\,(P+DW).
```
Replacing each graph by the chosen edges in it preserves (I). We make this replacement for the rest of the proof. In Lean (I) is written in the equivalent weighted form. Give each label a nonnegative integer weight, and each edge the smaller of its endpoint weights. Sum (I) over sets of labels of weight at least $i$ for all positive integers $i$.

**Why a second tree?** Put the list at the leaves of a balanced binary tree of height $h$. An edge can recur many times in one child while having just one occurrence in the other. In this case even a long list of earlier occurrences may lie on a single path. What matters along such a path is the order of the depths where those occurrences leave it. We use a second binary tree, on the $h$ possible depths. Its height is logarithmic in $h$. It will also let the two endpoints agree on the cuts needed to use (I).

We will call a quantity **small** if it is bounded by a fixed polynomial in
$`J=1+\lfloor\log_2 h\rfloor`$ with coefficients and degree depending only on $b$. Sums and products of a bounded number of small quantities are small. Every small quantity is at most $`(J+1)^{k_b}`$ for a suitable $`k_b`$.

[Problem in Lean](Voronoi/Timeline/Basic.lean) · [Estimate](Voronoi/Repetition/Count.lean) · [Dependence on height](Voronoi/Repetition/Growth.lean)

## 2. Splits and lists of cuts

The nodes in the time tree are consecutive cells. The root has depth zero and the leaves depth $h$. Empty cells are allowed. A **split** for an edge is a node whose two children both contain occurrences of that edge. An edge occurring $s$ times has $s-1$ splits, by counting the branchings in the subtree leading to its occurrences. Thus we need to count splits.

Fix a node $v$ at depth $d$. At every earlier split on the path to $v$, one occurrence lies in the sibling that the path leaves behind. These siblings are disjoint. The ones to the left of the path are in order of increasing depth, and the ones to the right in order of decreasing depth.

**List lemma.** Give each label $x$ a list $`L_x`$ of possible cut depths. Count an edge $xy$ at $v$ if there are cuts $`c_1,\ldots,c_b`$ in **both** lists, with earlier split depths $`a_1,\ldots,a_b`$ for this edge such that
```math
           a_1\le c_1\lt a_2\le c_2<\cdots\lt a_b\le c_b,\qquad a_b\lt d.
```
At most $`2^b D\sum_x |L_x|^b`$ different edges are counted at $v$.

Indeed, fix the cut word and the $b$ sides of the discarded siblings. For each entry, the possible siblings on its specified side lie in one interval disjoint from the intervals for the other entries. This follows from the path order just described. Take the span of the actual witnesses for each entry. Each edge occurs in every one of these intervals, and each endpoint has the prescribed cut word. Apply (I) on the set of labels having that word. Sum over the $2^b$ side choices and then the words. Each label occurs in the charge exactly once per possible word.

**Cut agreement.** A proposal $p$ by one endpoint and a proposal $q$ by the other can be reconciled using at most $J+1$ entries per proposal. For each proposed depth list the depth itself and the last index of the left half of every dyadic block of indices containing it, up through the block of length $2^J$. Here and below a block of length $s$ starts at a multiple of $s$. The smallest such block containing two distinct proposals puts them in opposite halves, so the two lists have a common entry between the proposals, inclusive. For equal proposals take the proposal itself.

For example, proposals 5 and 10 first share the block from 0 to 15. Both lists contain 7. If the two proposals lie between the same consecutive splits, the common cut works just as well as either proposal.

[Time cells](Voronoi/Repetition/Cells.lean) · [Splits](Voronoi/Repetition/Forks.lean) · [Earlier siblings](Voronoi/Repetition/History.lean) · [Time order](Voronoi/Repetition/Order.lean) · [List lemma](Voronoi/Repetition/Bills.lean) · [Bisection](Voronoi/Repetition/Bisection.lean)

## 3. A bound for the length of one path

For an index $t$, group earlier indices $`s<t`$ by the integer $`\lfloor\log_2(t-s)\rfloor`$. These groups are called distance bands. The final index of band $j$ is $t-2^j$. Listing all these final indices, for the nonnegative ones, costs at most $J$. If at least $b$ bands contain earlier splits, their final indices in increasing order give a cut word for the list lemma.

**Path lemma.** Let $`A\subseteq\{0,\ldots,h\}`$. If each $t\in A$ sees the earlier members of $A$ in fewer than $b$ distance bands, then $`|A|\le (J+1)^b`$.

For $b=0$ the set is empty. Otherwise take $m=\min A$ if it exists. Group the remaining entries by the band of their distance from $m$. Within one group $`[m+2^j,m+2^{j+1})`$, the distance to an earlier entry in this group is strictly smaller than $2^j$, while $m$ supplies band $j$ for every member. Thus within each of the at most $J$ groups the hypothesis holds with $b-1$. Induction gives
```math
                    |A|\le 1+J(J+1)^{b-1}\le(J+1)^b.
```

One can also keep just the indices that see fewer than $b$ bands of a larger set. They satisfy the same condition among themselves. This lets us ignore all the successful uses of the list lemma when bounding a path.

[Distance bands](Voronoi/Repetition/Bands.lean) · [Choosing cuts](Voronoi/Repetition/Pass.lean)

## 4. Branches with repetition on both sides

Fix an edge. Call a node **active** if it contains at least two occurrences. The active nodes form a tree unless there are none. Its branch nodes are precisely the splits where both children are active. We call these **forks**. Let $F$ count the forks over all edges. We prove that $F$ is at most a small factor times $P+DW$.

An active cell contains an event at each endpoint by separation. At a fork, each endpoint therefore has an event in **each** child. For a label $x$ let $`w_x(v)`$ count its events in the cell $v$. If $x$ has at least $B$ events in each child, call it rich at $v$. We use the integer
```math
                               B=2^{Jb}\ge h^b.
```
There are at most $W/B$ rich label-node pairs. In fact for a fixed label in any subtree, $B$ times the number of such nodes is at most $`\max(0,w_x(v)-B)`$ at the root $v$ of the subtree. This follows by adding the estimates for the children, with $B$ to spare if both have at least $B$ events. The same calculation with threshold 1 bounds the total number of event branchings by $W$.

**An inexpensive list at an ordinary node.** Truncate the event count at $2B$. For label $x$, call a step to a child light if the truncated count there is at most half the truncated count at the parent. Unless $x$ is rich at the parent, at least one of the two steps is light. Indeed the smaller child has fewer than $B$ events and at most half the untruncated count. On a path ending with a positive count there are at most $1+Jb$ light steps.

At $v$, a label with events in both children lists the distance cuts of Section 3 and the following proposals, enlarged by cut agreement.

* A rich label proposes every earlier depth.
* Any other such label proposes the starting depths of all its earlier light steps.

The remaining labels have empty lists. Call a fork **paid** if it passes the list lemma using earlier forks for its split depths. Over all $v$, the total number of paid forks is at most a small factor times $DW$. Indeed the ordinary lists have small size and occur at most $W$ times. Each rich list has size at most $J+h(J+1)$, whose $b$-th power is at most a small factor times $B$. There are at most $W/B$ of them.

**Bounding the unpaid forks.** Fix the edge $xy$. On any path there are at most $M=(J+1)^b$ unpaid forks, by the distance cuts and the path lemma. To bound the size of the whole tree we need one more fact. There is a nondecreasing integer rank between 0 and $5b$ along every path, and at each unpaid fork the rank increases on at least one of the two steps out of it.

To define the rank at a node, consider the earlier forks of this edge on the path, including any paid ones. A fork is marked for $x$ if the step taken there was light for $x$, and similarly for $y$. Add the following four counts, with the indicated caps.

* The number of earlier forks, capped at $b$.
* The number marked for $x$, capped at $b$.
* The number marked for $y$, capped at $b$.
* The length of a longest subsequence marked in turn for $x,y,x,y,\ldots$, capped at $2b$. Its depths must be strictly increasing.

At an unpaid fork, examine which endpoints are rich there.

* If both are rich, the first count is below its cap, since any $b$ earlier forks would work. Both steps increase it.
* If only $x$ is rich, the count for $y$ is below its cap. Otherwise take $b$ depths marked for $y$, all of them also listed by $x$. Some step increases the count for $y$. The other case is symmetric.
* If neither is rich, the last count is below its cap. Otherwise pair consecutive members of a subsequence of length $2b$. In each pair the first depth is proposed by $x$ and the second by $y$. Use cut agreement within each pair. The cuts thus obtained work with the first fork of each pair since the pairs are in strictly separated depth ranges. This would pay for the fork. Hence we can increase the last count by taking a light step for the endpoint needed next.

This proves the rank assertion. Delete the paid forks from this edge's active tree. Each deletion creates at most two new components. Inside a component follow the paths, ignoring nodes with just one active child. At every remaining fork designate one child on which the rank increases. Each path traverses at most $5b$ designated steps and visits at most $M$ forks. Consequently each component has a small number of forks. For instance, a path to a fork is specified by its number of preceding forks and the at most $5b$ positions where it takes the designated step. All other choices are forced. A missing child after deletion simply forbids that choice.

There are at most $P$ initial trees. Adding back the paid forks gives the claimed bound on $F$.

[Short lists](Voronoi/Repetition/Light.lean) · [Total cost](Voronoi/Repetition/Menu.lean) · [Alternation](Voronoi/Repetition/Alternation.lean) · [Rank](Voronoi/Repetition/Rank.lean) · [Progress at a fork](Voronoi/Repetition/Branch.lean) · [Tree bound](Voronoi/Repetition/Capacity.lean) · [Counting forks](Voronoi/Repetition/Critical.lean)

## 5. Splits that remove a single occurrence

A leaf of an active tree is a split into two single occurrences. The number of these leaves over all edges is at most $P+F$, since a nonempty binary tree has one more leaf than nodes with two children. Every remaining split removes a single occurrence on one side and continues with at least two on the other. Call this a **peel**.

For each edge assign every active node to the first leaf of its active tree below that node in some fixed order of the leaves. An assignment to a leaf persists along the rest of the path to the leaf. Indeed the set of available leaves can only shrink, and it retains the first one.

Fix one leaf and one side. Let $A$ be the set of depths of all peels on this side assigned to that leaf. We count the left peels and the right peels separately.

**An event branching along the path.** For any $`s<t`$ in $A$, each endpoint has an event branching at a depth in $`[s,t]`$ on the path to this leaf. To see it for left peels, consider the two singleton occurrences. An event between them is in the depth-$s$ cell and strictly before the continuing child at depth $t+1$. That child contains another event, since it is active. The two events diverge along the path at a depth in $`[s,t]`$. For right peels reverse time.

**Count the occupied depths.** Use the second binary tree from Section 2, with leaves $0,\ldots,2^J-1$. For each $k=0,\ldots,J-1$, divide the depths into blocks of length $`q=2^{k+1}`$ and number the blocks from zero. Let $`A_k`$ be the set of block indices meeting $A$. Count index $r$ at this level if its block contains members of $A$ in both halves. Over all levels the count is $`|A|-1`$ if $A$ is nonempty, again by counting branchings.

At a fixed level $k$ put aside the indices in $`A_k`$ that see fewer than $b$ distance bands of earlier members of $`A_k`$. By the path lemma there are at most $M$ such indices. Including the possible first member of $A$, this costs at most $1+JM$ per leaf and side.

**Charge a remaining block $r$.** Let $v$ be the node on the original time path at depth $rq$, the start of this block. Two peels, one in each half, show that both endpoints have event branchings somewhere below $v$ in this block of depths, allowing $v$ itself. Give each label with such a branching the list of distance cuts from block index $r$, converted to depths. More precisely, for a band ending at an earlier block $u$, take the cut $(u+1)q-1$. There are at most $J$ such cuts. The earlier peels in at least $b$ bands supply the earlier splits required by the list lemma.

Two details ensure that we can sum this charge.

* For a given edge, side, $k$ and $v$, only one leaf can create this charge. There was a peel assigned to this leaf strictly above $v$, because $b\ge1$. Its assignment persists down to $v$. Thus the leaf is determined by the edge and $v$.
* At a fixed $k$ there are at most $W$ nonempty lists, over all time nodes $v$ at depths divisible by $q$ and all labels. Each event branching can supply a list only at the ancestor at the start of its own block.

Consequently the list lemma bounds the remaining charges by $2^b D J^b W$ per level and side. Summing over levels, sides and leaves, the number of peels is at most
```math
                 2(1+JM)(P+F) + 2^{b+1}D J^{b+1}W .
```
This is a small factor times $P+DW$. The forks and last pairs obey the same bound, so adding at most $P$ first occurrences proves the repetition theorem.

[Last pairs](Voronoi/Repetition/Ends.lean) · [Assignment](Voronoi/Repetition/Peels.lean) · [Event branching](Voronoi/Repetition/Witness.lean) · [Tree of depths](Voronoi/Repetition/Dyadic.lean) · [Lists on blocks](Voronoi/Repetition/Block.lean) · [No duplication](Voronoi/Repetition/Project.lean) · [Total](Voronoi/Repetition/Count.lean)

## 6. Consequences for lines

Use the repetition theorem for each of the orders in [the interval proof](INTERVALS.md). All of them have length at most $n^4$, so use $`h=1+\lfloor\log_2(n^4)\rfloor`$. The number $b$ of disjoint intervals needed at each stage is fixed. The densities there are themselves bounded by fixed powers of $J+1$ up to constants, by Section 7 of the interval proof. The price argument and the recovery of a set from a pair use only sums, products and fixed powers of these bounds. There are a bounded number of stages. Consequently, apart from the two groupings of Section 7 of the interval proof, the entire factor is small. This applies both to exact sets and to the quartets counted in [the proof for large ties](EXCEPTIONS.md).

Each grouping costs $O(h)$. Use the same estimate for every sample of size at most $n$, since $h$ and $J$ are nondecreasing. The [transfer for incidences](Voronoi/Germ.lean) now gives $O(n^2 h^2 (J+1)^k)$ for the combined count on arbitrary lines. As $h=O(H)$ and $J+1=O(1+\log H)$, this proves the result.

The same substitution works in three [per-pair bounds](Voronoi/Repetition/Special.lean) for exact triples or quartets of skew lines. Let $P$ now count the different pairs in the sets under consideration. The exponent $k$ below may depend on the fixed separation constants.

* In one band of contact diameters as in [Section 6.1](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii), the bound becomes $O(P(1+\log H)^k)$.
* For [separated contacts with one transverse pair](TRANSVERSE.md) it is also $O(P(1+\log H)^k)$, across all scales. [Copies of labels](CHORDS.md) remove the angle condition.
* With [one transverse pair and no contact separation](NEARBY.md), the earlier proof gives $O(PH(1+\log H)^k)$. [Protected contacts](GUARDS.md) remove the factor $H$.

[Products of costs](Voronoi/Short/Slow.lean) · [Integer bound](Voronoi/Repetition/Growth.lean) · [Natural logarithms](Voronoi/Repetition/Logarithms.lean) · [Combined estimate](Voronoi/Repetition/Combined.lean) · [Theorem](Voronoi/Repetition.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
