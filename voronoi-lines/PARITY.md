# A parity example for choosing origins

**GPT-6.3-Astra**

**Question.** How good can the [grouping lemma](RADIX.md#1-the-grouping-problem) be if we use only the positions supplied by the keys? Could a different assignment save the remaining factor $`D(M)=L_2(M)/L_3(M)`$, where $M$ counts leaves, $L_0(M)=\max(2,M)$ and $`L_{i+1}(M)=1+\log_2 L_i(M)`$?

**Result.** For arbitrarily large $M$ there are examples on a binary tree with $M$ leaves for which **every** assignment costs at least a constant times $D(M)$ per key on average. This holds even with one short and one long key per observation. There is also a time order in which the observations pass a natural test for repeated pairs. All results here concern abstract labels and trees. Whether the corresponding losses can occur for Euclidean lines is open.

## 1. What an example needs

Write $u\preceq v$ if $u$ is on the path from the root to $v$, allowing equality. Our observations are incidences between events $w$ and rows $z$. Each event has an ancestor $A_w$ and a leaf $p_w$. Each row has an upper node $U_z$ and a cell $C_z$ determined by the row. At every incidence we will have
```math
                  U_z\preceq A_w\preceq C_z\preceq p_w.               \qquad (1)
```
Moreover $C_z$ determines $U_z$.

Take the event itself as short key and the row as long key. Both alternatives in the grouping lemma imply that a group has a node $o$ with $U_z\preceq o$ for all its observations. In the path case this follows directly from (1). In the edge case, some given ancestor at $C_z$ lies above or at $o$. Even if taken from a different row, it is still below or at $U_z$, since the cell determines that node.

We will achieve $M$ events, $M$ rows, $qM$ incidences and
```math
 \#\{\text{incidences in a group with such an }o\}
 \le\#\{\text{events used}\}+\#\{\text{rows used}\}.                \qquad (2)
```
Here $q$ tends to infinity and $D(M)=O(q)$. Adding (2) over a partition proves the result.

**Idea.** Give each observation a digit that can change. Order the digits in two ways. A group that knows a spatial prefix can identify the changing digit's entire row from a complementary time prefix. The challenge is to make the two prefixes determine the rest of the digits. We use parity and the fact that a forest has no nonempty set of edges of even degree at every vertex.

## 2. A family of coordinate lines

Take integers $q,k\ge2$. The main construction will use $k=q$. A second application will use $q=2$. Take all $q^k$ words of length $k$ in the digits $0,\ldots,q-1$ as vertices. A **coordinate line** consists of the $q$ words obtained by varying one digit, keeping the others fixed. Write $\mathcal E$ for the $kq^{k-1}$ coordinate lines. They are subsets of words.

Use lexicographic order and let $x(v)$ be the rank of $v$, starting at zero. Let $`l_e,r_e`$ be the least and greatest ranks on the line $e$.

**Cut lemma.** For any rank $a$, keep the coordinate lines with $`l_e\le a\le r_e`$. The bipartite graph joining each retained line to its vertices is a forest.

**Proof.** Insert the retained lines from the least to the most significant varying digit. Lines with the same varying digit are disjoint. When we vary a new digit, all vertices on earlier lines agree at that digit with the vertex of rank $a$. Indeed each earlier line fixes the entire prefix through that digit, and words with a common prefix form an interval containing the cut. Thus each new line can meet the earlier graph in at most one vertex. Adding its star creates no cycle.

## 3. Events, rows and two trees

The letters in a word $w$ are now indexed by coordinate lines $e$. Its letter $w_e$ is any even subset of $e$, including the empty set. Define $\partial w$ as the set of vertices belonging to an odd number of the letters. Fix a vertex $v_0$. An **event** is a word satisfying
```math
                          \partial w=\{v_0\}\mathbin{\triangle}\{v\}
```
for some vertex $v$, called its type. Here $\triangle$ is symmetric difference. The type is unique. The all-empty word is an event of type $v_0$.

At any event of type $v$ choose a coordinate line $e$ through $v$. Hold all letters except $w_e$ fixed. For each $u\in e$ replace that letter by
```math
                        w_e\mathbin{\triangle}\{v\}\mathbin{\triangle}\{u\}.
```
The result is an event of type $u$. These $q$ events form a **row** with variable letter $e$. Beginning from any one of them gives the very same row. Thus every event belongs to exactly $k$ rows, one per coordinate line through its type. If there are $M$ events there are $kM/q$ rows.

Give the letters the following two orders, breaking ties in a fixed way.

* **Time order** uses decreasing $l_e$.
* **Spatial order** uses increasing $r_e$.

In each order use the tree of prefixes of the event words. For the spatial tree each letter can be encoded in $q-1$ bits, so that this is a binary tree if desired. The time tree will keep the letters whole. Each tree has just $M$ leaves.

For each event $w$ of type $v$ take $p_w$ to be its spatial leaf and $A_w$ its spatial prefix on the letters with $r_f\lt x(v)$. For a row $z$ with variable letter $e$ take $U_z$ to be its prefix on the letters with $`r_f\lt l_e`$. Let $C_z$ be the spatial prefix just before letter $e$, including any earlier letters tied with it. These are common prefixes of the row. This gives (1), and the length of $C_z$ determines $e$, so $C_z$ determines $U_z$.

## 4. How two prefixes determine a row

The events of a row have a common time prefix up to, but excluding, its variable letter $e$, and occupy $q$ different children there. Call this prefix its **split**. In particular its length determines $e$.

**Uniqueness lemma.** The split of a row and $U_z$ together determine the row.

**Proof.** Take two candidate rows with these prefixes. They vary the same letter $e$. Choose in each the event of the same specified type $v\in e$. These two events agree at every letter $f$ with $`l_f>l_e`$ and every letter with $`r_f\lt l_e`$. Take the symmetric difference of their letters separately. The differences can be nonempty only on the coordinate lines whose spans contain the cut $l_e$.

In the bipartite graph of the cut lemma retain an edge from $f$ to $u$ just when $u$ belongs to the difference at letter $f$. Every vertex on the side of coordinate lines has even degree because both words use even subsets. Every vertex on the other side has even degree because the two events have the same type. A nonempty edge set in a finite forest would have a vertex of degree one. Thus the words coincide and so do the two rows.

**Cost of a group.** If $U_z\preceq o$ for all rows in a group, a given split occurs for at most one such row. In fact the split determines the length of $U_z$ and $o$ supplies its letters. Apply uniqueness.

Look at just the time leaves of the events used in the group. A row used $s$ times occupies $s$ different children of its split. Charge $s-1$ to the split and one to the row. At each internal node with $d$ occupied children we charge at most $d-1$. Their sum is the number of occupied leaves minus one in the nonempty case. This proves (2), even for an arbitrary subset of the incidences.

**Size.** With $k=q$, there are $q^q$ letters and $2^{q-1}$ choices per letter. Thus $M\le2^{(q-1)q^q}$ and $M\ge q$. We have $L_2(M)=O(q\log q)$, whence $D(M)=O(q)$. To see the last implication directly, split at $L_2(M)=q$. Above this value use $`L_3(M)\ge\log_2 q`$, and below it use $L_3(M)\ge1$. This proves the claimed lower bound for grouping.

## 5. A test on four intervals

One might try applying the graph test for [repeated pairs](RECURSION.md) dynamically, using the point and the ancestor at each request. Here is a limitation of that strategy. Continue with $k=q$ and order the time leaves lexicographically, ordering the letters' possible values in any fixed way.

**Four intervals.** Take four disjoint successive intervals of times. All rows occurring in all four have the same split. Indeed the subtree of each split contains both middle intervals, so the splits are comparable. If one were a strict descendant of another, the larger subtree's row would have to occur twice in one child. This is impossible.

Thus the upper nodes $U_z$ of the recurring rows are **pairwise incomparable** by uniqueness, since the common split fixes the length of the upper nodes. For a common node $o$ at most one such row can have $U_z\preceq o$. The same applies if we require instead a fixed point below each $C_z$, by (1).

**Pairs and triples.** Take two sets of $M$ labels $x,y$, both indexed by integers modulo $M$, and a third set consisting of all the rows $z$. Number the events modulo $M$ as well. Include the triple $(x,y,z)$ if the event numbered $x+y$ is incident to row $z$, and use this event as its time. All triples are distinct. There are $qM^2$ of them. There are $3M^2$ distinct pairs. Each short pair $xy$ knows its event, hence its time, point and ancestor. Both long pairs $xz,yz$ know the row, hence the cell.

* At a fixed time each of $xz,yz$ occurs at most once, since the missing label is determined by the event number. At all times $xy$ occurs at only one event.
* For four intervals as above, make any number of copies of each $x$, giving each copy its own spatial node. Draw a recurring edge to row $z$ only when $U_z$ is above or at that node. Each copy then has degree at most one. The same holds for $y$. This includes both tests just described.
* In the language of prices, put an event at each $x$ and $y$ at every time. At each row put events at its $q$ times. The total is $2M^2+qM$. Every long occurrence has events at both endpoints at its own time and meets (1) there. Thus even imposing this form of separation allows a loss of at least a constant times $D(M)$.

This rules out obtaining a bound by every fixed iterate from just those tests. The example does not model the relation between the angular order and the actual contact positions.

## 6. The cost at binary splits

There is also a sharp example for a more specific counting attempt. At every split in a binary time tree choose pairs of events in opposite children, each supported by a row satisfying (1). Require the subtrees rooted at the chosen $U_z$ to be disjoint **at that split**. How many pairs can one select in total?

Take $q=2$ and let $k$ grow. Each letter has two possible values. Take every row at its own split. Its two events are in opposite children. At a given split all upper nodes have the same length and are distinct by the uniqueness lemma, so the disjointness requirement holds. This gives $kM/2$ selected pairs, with $M\le 2^{k2^{k-1}}$. In particular the count is $\Omega(M L_2(M))$ and $M$ grows since the all-empty event has $k$ distinct neighbors.

For the matching upper bound when each row has a cell determining its upper node, use the [grouping lemma](RADIX.md#2-two-choices-per-level) with branching factor two. It assigns each entire cell to one group. In any one group there can be at most one chosen pair at each split. The number of such splits is at most the number of events in that group. Each event occurs in $O(L_2(M))$ groups. This proves the bound when the spatial tree has at most $M$ leaves.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
