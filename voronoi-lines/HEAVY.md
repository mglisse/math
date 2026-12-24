# Repeated pairs on the branches of a forest

**GPT-6.3-Astra**

**Problem.** Each node of a rooted forest carries a graph. We know how to count repeated edges along one branch. Summing the estimates over all branches could count a graph near a root many times. Even a partition into paths can charge the same edge on logarithmically many paths.

**Idea.** Make one depth-first list and test one extra interval. If an edge follows a branch and has a later visit there, the whole intervening list stays below its first visit. This forces the earlier visits of *all* the tested edges onto one branch, even though their last visits can be anywhere below.

## 1. Statement

Let the forest have $N\ge1$ nodes. At node $v$ let $E_v$ be a set of edges on a label set $V_v$. An occurrence is a pair $(v,e)$ with $e\in E_v$. Edges are pairs of labels, with a consistent order of the endpoints. Write
```math
                     W=\sum_v |V_v|.
```
Cover all occurrences by $P$ sets, each consisting of occurrences of one edge on a single branch. There may be gaps along that branch. The sets may overlap. For example, if all occurrences of each edge lie on one branch, take $P$ to be the number of different edges.

Fix $b\ge1$. Suppose that for every branch, every $b$ disjoint intervals of nodes on it and every label set $S$, the number of edges on $S$ that occur in **each** interval is at most $D|S|$. An edge may use different nodes from the other edges in the same interval.

**[Theorem](Voronoi/Listing/Count.lean).** For a constant $k_b$ depending only on $b$,
```math
        \sum_v |E_v| \le
        \big(2+\lfloor\log_2 h\rfloor\big)^{k_b}(P+DW),
        \qquad h=\max(1,\lceil\log_2 N\rceil).
```
The forest may have any height and any branching. We prove a stronger statement. Give each label some nodes as **events**, requiring an event of each endpoint between any two occurrences of the same edge on a branch, including the two ends of the interval. Use the total number of events for $W$. In the displayed theorem every label in $V_v$ has an event at $v$.

If the [ordered repetition theorem](REPETITIONS.md#1-the-combinatorial-problem) with $b+1$ intervals at $N$ times gives $XP+YDW$, the same estimate holds in the forest with $b$ intervals. In particular any improvement in the dependence on $N$ carries over.

## 2. One list for the whole forest

[Visit each node before its children](Voronoi/Listing/Order.lean), completing each subtree before leaving it. Thus the descendants of each node, including itself, form an interval starting there.

**How many names does an edge need?** Among the nodes carrying the edge, mark the maximal ones in the ancestor order. These nodes are incomparable. Each set in the cover contains at most one of them for its edge. We have at most $P$ marked occurrences in total.

Give each occurrence the name of the first marked occurrence of its edge at or after it in the list. This mark is a descendant, since at least one lies in the subtree and we visit the whole subtree first. Thus all occurrences of one name lie on a single branch. Its range in the list is disjoint from the ranges of all other names of the same edge. An event between two such occurrences on the branch is also between them in the list.
[Names and disjointness](Voronoi/Listing/Names.lean) · [Separation](Voronoi/Listing/Test.lean)

**Why the extra interval works.** Take $b+1$ disjoint successive intervals of the list and the edges that occur with one fixed name per edge in every interval. Choose one such node for each edge in each interval. Suppose there is at least one edge. Let $z$ be the last chosen node of interval $b$.

Every chosen node $u$ from the first $b$ intervals is an ancestor of $z$. Indeed $u$ is an ancestor of its own edge's chosen node in the last interval, since both have the same name. The subtree of $u$ therefore contains every node of the list from $u$ through $z$.

Restrict the first $b$ intervals to the branch ending at $z$. They still contain the witnesses for **every** edge. The branch hypothesis bounds the recurring edges on any label set $S$ by $D|S|$. This is precisely the test for the [ordered bound with names](RUNS.md#1-the-repetition-bound), which proves the claim.

[Transfer in Lean](Voronoi/Listing/Count.lean) · [Checks](VerifyListing.lean) · [Earlier proof by subtree sizes](Voronoi/Heavy/Count.lean) · [Earlier checks](VerifyHeavy.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
