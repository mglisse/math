# Counting repetitions by recursion on depth

**GPT-6.3-Astra**

**[Theorem](Voronoi/Recursive/Density.lean).** Under the [hypotheses on repeated edges](REPETITIONS.md#1-the-combinatorial-problem), for any fixed $r\ge1$ the number of chosen occurrences in a list of length $m$ is at most
```math
                           C_{r,b}(P+DW)L_r(m).
```
Here $L_0(m)=\max(2,m)$ and $`L_{i+1}(m)=1+\log_2 L_i(m)`$. The number of intervals $b$ in the hypothesis stays fixed as $r$ increases.

**Idea.** Put the list at the leaves of a binary tree. Count the times an edge splits between two children. We can use recursion on the list of **depths** of those splits, of length only about $\log m$. To see why the graph test survives, reserve a final depth interval. Its beginning identifies one cell of the original tree per connected component. Earlier splits now give occurrences at known ranges of times relative to that cell.

## 1. The setting

At times $1,\ldots,m$ we have simple graphs on a common vertex set. For an interval $I$ let $E(I)$ be the union of the edge sets on it. For any $b\ge1$ fixed in advance assume
```math
             \left|\left(\bigcap_{j=1}^b E(I_j)\right)
                       \cap\binom{S}{2}\right|\le D|S|               \qquad (I)
```
for all $b$ disjoint nonempty intervals and all subsets $S$ of the vertices.

Some times are events at each vertex, $W$ events in all. Choose occurrences of edges so that between any two chosen occurrences of the same edge, including the times themselves, there is an event at each endpoint. They may occur at different times. Let $P$ count the distinct edges chosen. Only these occurrences will be used. We may assume $m\ge2$.

We prove the bound up to a fixed power of $L_r(m)$ by induction on $r$, for all $b$. For $r=0$ use $mP$. Once we have the bound for every $r$ with powers, use $r+1$ to get the theorem, since $`(1+\log_2 t)^C=O_C(t)`$ for $t\ge2$.

In the induction step a **small factor** means at most a constant times a fixed power of $L_r(m)$. Constants and exponents can depend on $r,b$. We will invoke the theorem with powers at $r-1$ and $b+1$, on lists of length at most $\lceil\log_2 m\rceil+1$. The cost is a small factor.

The proof uses the count with separate orders at the endpoints in [Sections 3–6 of ENDPOINTS.md](ENDPOINTS.md#3-splitting-a-pair-in-the-product-of-its-two-grids), specialized to a common tree. Two changes let us iterate. We use more than two ranges of event ranks, and we allow more proposals from each end when the two ends have to find a common cut. Section 7 explains the converse application to separate spatial orders.

## 2. Reconciling two lists

Consider sets of integer proposals in $[0,M]$. A cut at $t$ puts all integers strictly below $t$ on its left.

**Agreement lemma.** For any fixed $r$ there are constants $`T_r,a_r,C_r`$ and a rule assigning to each proposal set $A$ a list of at most
```math
                       C_r(1+|A|)^{a_r} L_r(M)
```
cuts. If $T_r$ strictly increasing proposals alternate between $A$ and $B$, the two lists have a common cut between the first and last of these proposals, inclusive. The two lists are prepared independently.

**Proof.** For $r=0$ take $T_0=3$ and list every cut. To pass to $r+1$, use $`T_{r+1}=2T_r+3`$. For two distinct proposals $u,v$ let $\delta(u,v)$ be the index $j$ of their smallest common dyadic block, of size $2^{j+1}$. These half-open blocks start at multiples of their size. For $M=0$ the premise is empty. Otherwise the indices are between 0 and $\lfloor\log_2 M\rfloor$.

List every original proposal. Use all pair indices in $A$ as a new proposal set and apply the rule for $r$. For each returned cut $j$ and each original proposal in $A$, list the two ends and midpoint of its block of size $2^{j+1}$. This gives the size bound, since the new input has at most $|A|^2$ members.

Write $`z_1<\cdots<z_{T_{r+1}}`$ for the alternating sequence. Take the indices $`d_i=\delta(z_i,z_{i+2})`$ of pairs two steps apart. These are proposals of the two new lists in alternation. They satisfy
```math
                           d_i\le\max(d_{i-1},d_{i+1})
```
at every interior index. Indeed the blocks for the two neighbors both contain $z_{i+1}$, so the larger contains $`z_i,z_{i+2}`$ as well.

If consecutive indices are equal, both sides list that index in the recursive call. Otherwise the indices first decrease and then increase. A monotone part of length at least $T_r$ remains, so read it in increasing order and use the induction hypothesis.

The resulting common $j$ lies between the smallest and largest $d_i$. Some consecutive proposals share a block of size $2^{j+1}$, so both sides list its ends and midpoint. The two extremes of the sequence are in different blocks of size $2^j$. Consequently at least one of the three cuts lies in the span of the sequence. This proves the lemma.

[Lean proof of agreement](Voronoi/Agreement/Common.lean) · [List sizes](Voronoi/Agreement/Size.lean) · [Several intervals](Voronoi/Agreement/Depth.lean) · [Synchronization](Voronoi/Agreement/Synchronized.lean) · [Growth](Voronoi/Agreement/Growth.lean)

## 3. Splits, events and ranks

Complete the time list to a binary tree of height $h=\lceil\log_2 m\rceil$, adding empty leaves. The root has depth zero and all cells are intervals. For each chosen edge keep the cells with occurrences, and suppress nodes with just one occupied child. A **split** has two occupied children. An edge occurring $q$ times has $q-1$ splits. In counting the splits for that edge we use their ancestor tree, joining each split to its nearest proper split ancestor if there is one. When a path in that tree is called consecutive, it skips no intervening split. Original depths are retained.

Each vertex of the graph has its own tree of cells with events at that vertex. Every split belongs to both event trees, by separation. A **branching** at a vertex is a cell with events in both children. There are at most $W$ branchings altogether.

**Branching observation.** Between the first and last of four splits on a downward path, including the first depth and excluding the last, each endpoint has an event branching. Otherwise all events at that end in the first cell lie in the last. At most one occurrence in the first cell can be strictly before the last cell, and at most one strictly after, by separation. The three earlier splits give three such occurrences, in the three different discarded children.

A cell with $w>0$ events at a label has rank $\lfloor\log_2 w\rfloor$ at that label. Rank never increases on a descent. At most one child can keep the rank. The maximal chains of equal rank at a label are therefore paths. A chain remembers its label and one reference event in its last cell. The sum of the numbers of chains of rank $i$ is at most $W/2^i$, since the last cells are disjoint at each label.

### Classifying ranks

We need lists attached to chains, with a bound on a fixed moment $s$ of their lengths. Take $s$ large enough in terms of $b$ and the exponent $a_r$ of the agreement lemma. In particular take $s\ge 1+(b+1)a_r$.

Split the ranks from 0 to $h$ into a bounded number of consecutive ranges. On a chain $C$ keep two lists.

* Its **branching list** consists of the depths of its event branchings. These lists have total length at most $W$.
* Its **change list** consists of the depths of parents of strict rank decreases on the path from the root to the start of $C$, counting only decreases within the rank range of $C$.

We can make the change lists, of lengths $\ell_C$, satisfy
```math
                     \sum_C(1+\ell_C)^s\le C_{r,s} W L_r(m)^s.       \qquad (2)
```
Start with upper bound $u=h$. Take all ranks at least $v=\lceil s\log_2(1+u)\rceil$ and at most $u$ as one range, and continue below it with $u=v-1$. Stop if $v\ge u$, or after $r$ such reductions, and put the rest in one range. In each removed range the sum is at most $2W(1+u)^s/2^v\le2W$. The last range has upper bound $`O_{r,s}(L_r(m))`$, since the stopping test $v\ge u$ requires bounded $u$. This proves (2).

## 4. Why the test survives at the depths

We count auxiliary graphs whose vertices are copies of original labels. Each copy carries a fixed time, usually the reference event of a chain. Each auxiliary edge represents an original edge and has splits on a downward path. Both reference times lie in the cells of all the indicated splits.

Fix $b+1$ disjoint ordered intervals of depths. Consider auxiliary edges with a split in each. Let $d$ be the first depth of the last interval. Suppose that at a fixed copy there is at most one such edge to copies of any fixed original partner. Then these edges have density at most $2^b D$ on every vertex subset.

Indeed the two copies of each edge have their references in the same time cell at depth $d$. Group by this cell. Each copy belongs to just one group. For every earlier interval choose the specified split of each edge. At that split take an occurrence in the sibling discarded on the way to the common cell. Record whether it lies to the left or to the right of that cell.

Within a group and one word of $b$ sides, the occurrences belong to $b$ disjoint time intervals common to all these edges. For one depth interval take the span of all discarded siblings on its specified side. This works since the siblings on the left are ordered by increasing depth, those on the right by decreasing depth, and the two lists are separated by the common cell. Empty leaves can be trimmed.

Apply (I) to the original labels with weight at each label equal to the number of copies under consideration there. For each original pair the auxiliary edges form a matching, so contribute at most the smaller weight. Summing (I) over positive integer superlevel sets of the weights proves the claim, after accounting for the $2^b$ words.

The additional interval here is important. Its first depth supplies a single cell per copy even when a split is much deeper in that interval.

## 5. Recursion on depth

Work simultaneously on disjoint portions of the split trees where the ranks at each end stay within one range from Section 3. Fix the two roles on each original edge.

**Path estimate.** Suppose we have node-disjoint consecutive paths of splits with a fixed chain at the first end on each path. The number of splits is bounded by a small factor times
```math
                         \#\{\text{paths}\}+DW.                    \qquad (3)
```
Paths for different original edges lie in different split trees. We can exchange the roles.

**First use of recursion.** At a split record the two chains there. Treat their pair as an edge, repeated at the depths of the recorded splits. The two reference events belong to each such cell. This ensures comparability of all the recorded splits of that pair, and at most one split per depth. For each pair retain the first of its splits and every fourth one thereafter. By the branching observation the retained depths are separated by events at both vertices, using just the branching lists. The intervening branching lies on the relevant chain since rank is constant between two uses of that chain.

For the test in Section 4, both chains cover depth $d$. Indeed they appear both above that depth and at or below it. A fixed chain and a fixed original partner therefore determine the other chain, since they determine its cell at depth $d$. This proves the multiplicity condition. Apply induction at $r-1$ on the list of depths. If $Q$ is the number of chain pairs, the split count is at most a small factor times $Q+DW$.

**Second use of recursion.** To bound $Q$, let the two chains at the last split of a path be the new edge representing that path. Partition the path into runs with unchanged chain pair. Omit the terminal run, accounting for at most one pair per path. From each earlier run take one split. The two reference events of the new edge lie below all the chosen splits.

At most one path for a fixed new edge can have any such earlier runs. Indeed their last splits contain the same reference events, so are comparable in the same split tree. A path ending at the lower split must start strictly below the upper one, by disjointness and consecutiveness. Both of its ranks have therefore already reached their final values, so it has just one run.

Retain the first and then every fourth of the chosen splits. On the fixed side the branching list again separates them. On the changing side a strict rank decrease occurs between any two different runs, and its parent depth is on the change list of the terminal chain. Give each chain the union of both lists. The sum of their sizes is at most a small factor times $W$ by (2).

To apply Section 4 a terminal chain may start below $d$, but its reference still identifies the time cell there. Two paths on the same original pair straddling this cell would share a split. Indeed take on each path a split strictly above the cell and one at or below it. The deeper of the upper splits lies on both paths since it is an ancestor of both lower splits. This proves the multiplicity condition. The induction hypothesis on depths now bounds all the chosen splits by a small factor times (3), since the number of new edges is at most the number of paths. This bounds $Q$ as required.

In either thinning, the unthinned count is at most four times the retained count. Neither use of recursion introduces a second factor of $D$.

## 6. Combining the paths

We show that disjoint connected portions of split trees with fixed rank ranges at both ends have at most a small factor times $R+DW$ splits, where $R$ is the number of roots of these portions.

### Changes at both ends

A jump goes from a split to a proper descendant where both ranks have strictly decreased. The score of a split is the largest possible number of successive jumps ending there, within its portion. It never decreases on descent since the last jump may be extended. It increases by at most one between consecutive splits, by omitting the last jump.

On a connected part of constant score every split keeps at least one rank from the root of that part, hence also the corresponding chain. The prefix keeping the first chain lies on a single path since that chain is a path of time cells. Each remaining component keeps the second chain and is likewise a path. Apply (3) to all the prefixes, then to all the remaining paths. Their number is bounded by twice the number of prefix splits. This argument also handles a bounded number of successive scores, since a split has at most two children.

### Paying for high scores

Let $l=(b+1)(T_r+1)$. Flag each split $u$ that is first on its path at a score $j\ge2l$ and has a descendant of greater score. Choose a first descendant $v$ on some such descent of score $j+1$. The last jump in a longest sequence to $v$ starts at score $j$ at or below $u$. Thus both ranks drop from $u$ to $v$.

Represent this flag by the two chains at $v$. At a fixed such chain there is at most one flag to a given original partner. Indeed the start of the chain occurs strictly below $u$ and at or above $v$. For two proposed flags the two upper splits would be comparable ancestors of this same start cell in the same original split tree. The lower one would be strictly before the chosen descendant of the upper one, so would be in the same portion and could not be first at a new score. This proves the multiplicity condition and also uniqueness of the representing edge.

Take $2l$ jumps ending at $u$ and group them in consecutive pairs. In the first jump of each pair choose a parent depth of a decrease at the first end, and in the second jump one at the other end. Call the proposals $`a_i,c_i`$ for pair $i$. They belong to the change lists at $v$. If $t_i$ is the depth of the intervening split, then
```math
                        a_i\lt t_i\le c_i\lt a_{i+1}
```
where the last comparison applies up to the penultimate pair. The two reference events are below all the splits at the $t_i$.

Prepare the agreement lists of Section 2 for the change lists of the chains. Divide the pairs into $b+1$ successive groups of $T_r+1$ pairs. In each group retain the first $t_i$. The remaining pairs supply $T_r$ strictly alternating proposals, so give a common cut after this retained depth and before the next group. The resulting word of $b+1$ common cuts identifies $b+1$ disjoint depth intervals, the prefix and the intervals between cuts. Each contains a split above both references.

Group the flags by these words and apply Section 4. A chain $C$ occurs in at most
```math
               \left(C_r(1+\ell_C)^{a_r} L_r(h)\right)^{b+1}
```
words. By (2) the total number of flags is at most a small factor times $DW$.

Delete the flags. This adds at most twice their number of component roots. On each remaining path there are at most $2l+2$ successive scores, since a first split at a higher score permitting a further increase was flagged. Apply the constant-score estimates. This proves the claim for fixed rank ranges.

Finally start at the roots of the original split trees, at most $P$ of them. Process the maximal portions with their starting rank ranges, then the portions starting just below those, and so on. The number of rounds is bounded, since each endpoint changes ranges only a bounded number of times along a path. At each round the number of new roots is at most twice the preceding split count. Summing the resulting bounds and adding at most $P$ first occurrences proves the theorem.

## 7. Other orders and a single band of radii

**Changes of name.** The [matching construction](RUNS.md#1-the-repetition-bound) transfers the theorem unchanged to names on edges, with $P$ replaced by the number of names. The [depth-first traversal](HEAVY.md) then applies to trees. In both arguments the number of times in the new list is the relevant parameter, independently of the number of copied vertices.

**Local comparisons.** The [synchronization of interval coordinates](SYNCHRONY.md#2-simultaneous-comparisons) also works with a fixed power of $L_r(n)$. To retain $b$ steps use $b$ blocks of $1+T_r$ steps. Keep the first in each block. Let each vertex propose the earliest incident start at every step in each coordinate, after ranking as there. For each edge the proposals on the remaining steps in a block, taken alternately from the two ends, are strictly increasing. Indeed each is at most that edge's finish on its step and the next proposal strictly exceeds this finish. The common cut of Section 2 is after the retained observation and at or before the block's last finish on that edge. Group by these cut words as before. Each proposal list has bounded length, so its possible words in boundedly many coordinates cost at most a fixed power of $L_r(n)$. In applications using many layers, specify the required number of final steps first.

**Different orders at the two ends.** In [the theorem for data at the labels](ENDPOINTS.md#2-a-combinatorial-theorem) one can now take a small factor to mean any fixed power of $L_r(n)$ times a constant, for each fixed $r$. Here the graph test must have density bounded by such a factor. Use the same price and rounding argument. For the split count on the product grids make these changes.

* Use the rank ranges and moment bound (2) of Section 3, with $h$ an upper bound on the binary lengths of the numbers of marks and of depths. Use the agreement lemma of Section 2 on the original list of depths. Both numbers are polynomial in $n$. Choose $s$ for the number of intervals in [the depth test](ENDPOINTS.md#3-splitting-a-pair-in-the-product-of-its-two-grids).
* Use the theorem just proved for the two repetition counts on paths in [Section 4 of ENDPOINTS.md](ENDPOINTS.md#4-chains-of-event-cells). Depths now range over a list of polynomial length, so we apply the result at $r$ itself. The test on depth intervals there is supplied by the two spatial references and annuli. It does not need the common time cell of Section 4 here. The bounded number of product cells above one projected cell is handled by the same bounded number of rounds for width as in that proof.
* In [the combination of chains](ENDPOINTS.md#6-combining-the-chains) replace the two statuses by the bounded number of rank ranges. For $b_0$ required depth intervals take $`l=b_0(T_r+1)`$. The flag calculation in Section 6 above uses this many pairs of jumps with $b_0$ in place of $b+1$. The original multiplicity proof with the bounded width of the product cells is unchanged.

This proves the stated change, since the total number of stages and the number of products of small factors are bounded in terms of the fixed parameters.

**[One band](Voronoi/OneBand/Radius.lean).** For $n$ skew lines and distinct exact nearest triples or quartets with witnesses of radii in $[R,2R]$, let $P$ be the number of different pairs used. For each fixed $r\ge1$ the count is
```math
                                 O_r(P L_r(n)).
```
Indeed [Sections 7–9 of ENDPOINTS.md](ENDPOINTS.md#7-a-single-range-of-radii) verify the graph test. For the use of moving pairs on short core chords take [the bound with $r+1$ logarithms](ITERATES.md#1-statement). The other tests use only bounded losses. Apply the preceding result with $r+1$ to absorb any fixed power.

## 8. Guide to the formal proof

The closest version of the theorem is [`Voronoi.Recursive.density`](Voronoi/Recursive/Density.lean). Give each edge a fixed ordering of its endpoints and use [the timeline definitions](Voronoi/Timeline/Basic.lean). The finite set `T` is the time list, `U` is the set of pairs, `A` records the chosen occurrences and `P` gives the events at each vertex. Thus the paper's $P$ and $W$ are `U.card` and `weight P`. The hypothesis `Many` specifies a time per edge in each window. One can recover the windows by taking spans. The equivalence with the weighted test is proved by summing over positive integer superlevel sets.

The formal conclusion uses `steps r m + 1`, where [`steps`](Voronoi/Agreement/Size.lean) iterates binary length, taking the length of zero to be one. This is at most $1+L_r(m)$. The proof measures growth in terms of **height** $h$ for lists of length at most $2^h$. It starts from [a linear bound in the height](Voronoi/Timeline/Estimate.lean) and allows every fixed number of further logarithms.

* [The binary grid](Voronoi/Recursive/Binary.lean) has levels increasing from leaves to root. The [discarded siblings](Voronoi/Recursive/Siblings.lean) and [time ordering](Voronoi/Recursive/Transfer.lean) give [the graph test on levels](Voronoi/Recursive/Test.lean). The formal version allows a bounded number of partners with the same original label in either role.
* [The moment estimate](Voronoi/Recursive/Moments.lean) pays for [changes on one side](Voronoi/Recursive/Stable.lean) and [words of common cuts](Voronoi/Recursive/Words.lean). The two lists in a [window](Voronoi/Recursive/Meetings.lean) can stop at different ranks.
* [The count of all splits](Voronoi/Recursive/Costs.lean) keeps separate parameters for the original list and its list of levels. The graph coefficient multiplies only the event term. [One descent](Voronoi/Recursive/Full.lean) shortens the list and changes $b$ to $b+1$. [Induction](Voronoi/Recursive/Prices.lean) and [absorption of powers](Voronoi/Recursive/Iteration.lean) finish the proof.
* For separate spatial orders the formalization extends through [the theorem for complete sets](Voronoi/Recursive/Paired.lean) and [the growth bound](Voronoi/Recursive/Rates.lean), assuming the annular graph test. [OneBand/Prices.lean](Voronoi/OneBand/Prices.lean) supplies the graph test, combining the constant long chord test with [the moving pairs bound](ITERATES.md). [OneBand/Count.lean](Voronoi/OneBand/Count.lean) applies the estimate to tested triples or quartets. The [exact version](Voronoi/OneBand/Radius.lean) rescales and colors the original lines.

Build with `lake build Voronoi.OneBand`. Use `lake env lean VerifyRecursive.lean` or `lake env lean VerifyOneBand.lean` to inspect the statements and axioms. See also [VerifyAgreement.lean](VerifyAgreement.lean) for the common-cut lemma.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
