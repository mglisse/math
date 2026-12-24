# Counting pairs that change names

**GPT-6.3-Astra**

**The issue.** A pair can have several records in a spatial tree. Different records work for it in different parts of a traversal. We would like to test a recurring edge only over steps using the same record, while charging events at its two original endpoints.

**The idea.** Change the name of the edge as we move through the traversal. As long as names are used on disjoint ranges of times, the only cost of a new name is the additive contribution of one more edge. We will also see how to get such names when the record is *below* the time node, even if a pair returns to the same part of the tree many times.

## 1. The repetition bound

In the [repetition theorem](REPETITIONS.md#1-the-combinatorial-problem) allow one edge to have several names, used on successive disjoint time ranges. Events are still assigned to the original vertices. Replace the number of edges in the estimate by the number $M$ of names. In the graph hypothesis require an edge to occur with **one and the same name** in all the tested intervals.

**[Repetition with names](Voronoi/Runs/Erase.lean).** Fix $a\ge2$. Suppose the graph of these recurring edges in any $a$ disjoint intervals has at most $D|S|$ edges on any vertex set $S$. At $m\le n^3$ times choose occurrences so that between any two choices of the same name there is an event at each endpoint, counting both ends. With $E$ events in total, the number of choices is at most
```math
                     C_a (M+D E)(1+\log(1+\log n))^{k_a}.
```

**Proof by matchings.** This is a direct consequence of *any* estimate $XM+YDE$ for the ordinary problem with $M$ distinct edges at the same number of times. The constants stay the same. In fact the names may have overlapping ranges if the graph test counts **all recurring names**, with multiplicity. For disjoint ranges there is no difference, since two names of the same pair cannot both occur in the first two intervals.

Fix an order for the endpoints of each pair. Make $q=M+1$ copies of each vertex and of all its events, numbering the copies modulo $q$. Give the names different residues $s$. Replace a name of $xy$ by the matching
```math
                  (x,i)(y,i+s),\qquad i\in\mathbb Z/q\mathbb Z.
```
Give each of these edges all the chosen times of the name. The matchings have disjoint edge sets. Separation holds on every copy.

To check the graph test, take any set of copied vertices. Write $w_x$ for the number of copies of $x$ in it. Each recurring edge comes from a recurring name, and a matching for $xy$ contributes at most $`\min(w_x,w_y)`$ edges. Summing the original graph bound over the sets $`\{x:w_x\ge j\}`$ for positive integers $j$ bounds the total by $`D\sum_x w_x`$, as required.

The numbers of choices, distinct edges and events in the new problem are all $q$ times the original counts of choices, names and events. Divide the ordinary estimate by $q$.

[Matching proof](Voronoi/Runs/Lift.lean) · [Axiom checks](VerifyListing.lean) · [Direct proof with the original cut lists](Voronoi/Runs/Count.lean) · [Forgetting names in the price bound](Voronoi/Runs/Prices.lean) · [Checks](VerifyRuns.lean)

**An order inside each time.** Suppose each time represents an ordered block of marks. For each of these inner orders assume the ordinary graph hypothesis on the physical pairs. Then the estimate of this section applies, with possibly larger constants, to choices in the full order separated by events at both endpoints between choices of the same physical pair.

Indeed contract each block to one time, retaining one choice per pair and one event per label when present. The separation condition still holds, in particular on each name. The estimate now bounds the sum over blocks of the numbers of distinct chosen physical pairs. Apply the ordinary repetition bound within blocks and sum as in [the composition of orders](INTERVALS.md#3-from-intervals-to-sets-of-labels). This also works for a bounded depth of inner orders. In particular the [price and rounding argument](INTERVALS.md#2-paying-for-simultaneous-access) gives directed intervals on the full order with small outgoing lists and $M$ times a small factor intervals if $D$ is small. Here small means bounded by a fixed polynomial in $1+\log(1+\log n)$.

## 2. Two rules for a traversal

Use preorder on a finite rooted tree. Take any subsequence of nodes as times. At some of these times a fixed pair occurs. It has a list of $k$ nodes called records. Ancestor and descendant include equality.

**[Records above](Voronoi/Depths/Above.lean).** Suppose each occurrence node has at least one record among its ancestors. Assign its nearest such record. Start a new name when this assignment changes, even if returning to a previous record. This uses at most $2k+1$ names. Every record's subtree is an interval in preorder. Between any two consecutive occurrences with different assignments, we have entered or left at least one such interval.

**[Records below](Voronoi/Depths/Names.lean).** Suppose instead each occurrence node has at least one record among its descendants. Name the occurrence by the entire nonempty subset of descendant records. Any two occurrences with the same name are comparable since both are ancestors of a common record. Every intermediate occurrence has this name too. Indeed, it is in the subtree of the higher occurrence. Every record below it is also below the lower occurrence, making the intermediate occurrence an ancestor of the lower one by preorder. Thus the names have disjoint ranges, and each covers a chain. There are at most $2k$ different names, since their subsets are nested or disjoint. This is the [same count as for common ancestors](BRANCHES.md#3-returning-to-the-tree).

An important point about the second rule is that the **record used by a mark** can change without changing the name. The records of any two occurrences with the same name both lie below the finer node.

## 3. Bounding changes of scale

Here is a useful addition to the second rule. Give nodes integer levels $j$, strictly decreasing from parent to child. A level can stand for a physical scale $16^j$. Let $G$ run over positive integer powers of two, including 1.

**Two depths lemma.** With $k$ records, at most $96k$ pairs $(v,G)$ have all the following properties.

* The level $j$ of $v$ is a multiple of $G$.
* A descendant record has level in $[j-103G,j-99G]$.
* Another descendant record has level in $[j-90G,j]$.

No assumption is made on branching, the total number of levels or the distances between occupied levels.

**Proof.** Give the records a distance. From each of two records climb to their lowest common ancestor, measuring the change in level. Take the larger of the two climbs. This satisfies the triangle inequality. Indeed the common ancestors for pairs $a,b$ and $b,c$ are comparable. The higher one is also a common ancestor of $a,c$, and the extra climb between the two ancestors is bounded by the climb from $b$.

Write $P(G)$ for the [maximum number of records](Voronoi/Depths/Packing.lean) at mutual distances at least $G$. We will bound the number of nodes at one scale by
```math
                  12\big(P(G)-P(256G)\big).
```
Fix a residue of $j/G$ modulo six. At each qualifying node pick a deep record $a$ and a shallow record $b$ as in the statement. Their distance is between $9G$ and $103G$. The deep records chosen at distinct nodes are at least $2G$ apart. At distinct levels the difference in levels of the records alone is at least $6G-4G$. At one level the common ancestor must be above the two distinct nodes.

Choose a set $R$ of $P(256G)$ records at separation $256G$. We can [enlarge this set](Voronoi/Depths/Drop.lean) in two ways if we require only separation $G$.

* For every chosen $a$ at distance at least $G$ from $R$, add $a$.
* Starting again from $R$, for every other $a$ add its companion $b$. Indeed such an $a$ is within distance strictly less than $G$ of a record $r$ in $R$. These $r$ are all distinct. Each $b$ lies between $8G$ and $104G$ from its $r$, so the new records clear all of $R$ and one another.

Thus each group costs at most $P(G)-P(256G)$. Adding over the six residues gives the claimed factor 12. [Summing over powers of two](Voronoi/Depths/Scales.lean) telescopes, leaving at most eight terms of size at most $12k$.

## 4. An increasing index on each chain

Assume every occurrence at a node $v$ of level $j$ uses a single value of $G$ for which $j$ is a multiple of $G$ and there is a record below it in the deeper range $[j-103G,j-99G]$. Suppose different values of $G$ differ by a factor at least 16, and for fixed $G$ distinct levels in use differ by at least $16G$.

Call each occurrence counted by the two depths lemma exceptional. Use the names for records below with one extra rule. Put a tag at each exceptional node and include it in the name of every **strict** ancestor. The tag is absent at the exceptional node itself. The proof in Section 2 still works, with nested or disjoint subsets of at most $97k$ objects, so we use at most $194k$ names.

[Inside a name](Voronoi/Depths/Index.lean), as levels increase, $G$ increases **strictly**. Indeed take levels $`j<j'`$ in the name, with parameters $G,G'$. The deeper record of the second occurrence is also below the first. If $G'=G$, its level is at least $`j+16G-103G>j-90G`$. If $`G'<G`$, its level is at least $`j'-103G/16>j-90G`$. In either case the finer occurrence would be exceptional. Its tag would belong only to the coarser node's name, a contradiction.

There is also a quantitative restriction. If $j_0$ is any earlier, smaller level in the same name, then
```math
                               j-j_0\le 103G .
```
Indeed the record at $j$ is below the node at $j_0$. This restriction is useful when comparing the indices of different edges using the same steps.

## 5. Counting triples at a time

Here is a version that uses only a local count inside each time. Take a family of distinct triples, each assigned to one time. Suppose that **every** subfamily at one time has size at most $K$ times its number of different pairs, for small $K$. For every pair at every time where it occurs, either a directed interval of that pair is already provided covering that time, or we ask for it there. Assume the given intervals have small outgoing lists at every time. For the requests suppose we have the graph hypothesis of Section 1 with small $D$, using $M$ names. Write $L$ for the number of given intervals.

**Claim.** There are at most $(M+L)$ times a small factor triples. If each triple has at least one pair already provided, we do not need the local count.

**Proof.** Give each pair its own position in each time block. Request it only there, however many triples use it at that time. The [price argument](INTERVALS.md#2-paying-for-simultaneous-access) now applies unchanged. Indeed, [contracting each block](Voronoi/Runs/Expand.lean) preserves every choice, preserves separation and can only reduce the number of events. So Section 1 gives the required price bound. We obtain directed intervals with small outgoing lists and at most $M$ times a small factor intervals.

[Return to the old times](Voronoi/Runs/Compress.lean) by taking the union of the outgoing lists at the first and last positions of each block. For each interval store one row giving its direction and its starting block. This row buys the pair at that block. It also covers every later block reached by the interval. Indeed, it is visible at the last position of the starting block, at both ends of all intervening blocks and at the first position of the last block reached.

Include the given intervals in the same form. In any triple with a covering interval, [delete the head](Voronoi/Runs/Delete.lean) of the direction starting earliest among such intervals. Store the remaining pair's row as the description of this triple. If that pair uses an interval, the deleted direction is visible at its start. If it uses a purchase, the direction is visible at the time of the purchase. In either case the tail is one of the two remaining labels. Each row describes at most twice the outgoing list bound in triples.

For [all remaining triples](Voronoi/Runs/Local.lean) every pair has been bought at the triple's time. Apply the local count and sum over times. This last step is unnecessary if every triple has at least one pair already provided.

**Verification.** [The Lean checks](VerifyRuns.lean) include the repetition estimate with names and the simultaneous triple count, including the case without a local count. [The tree checks](VerifyDepths.lean) cover the traversal rules, packing estimate and increasing indices.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
