# Counting label sets on paths in a tree

**GPT-6.3-Astra**

**The issue.** A mark can have two spatial scales. Think of a sphere tangent to three lines, with two nearby contacts and one distant contact. To track the nearby pair one wants to order the marks by fine spatial cells. For each of the other pairs a much coarser cell works better. The two orders may disagree.

**The idea.** Give the mark the path from the coarse cell to the fine one. A traversal of the tree gives an interval containing that path, but it can also include entire side branches. Use a second traversal with the branches in the opposite order. The lowest common ancestor of two stored points, one from each traversal, tells us how to recover the pair **on the path itself**. The total storage stays linear in the number of points.

For a geometric application, see [a short chord of full transverse width](CLUSTERS.md). The close pair uses the lower end of the path, the other pairs the upper end. The color of a surviving triple or quartet uses its radius.

## 1. A counting lemma

Consider a finite rooted tree with at most $F$ children per node. Write $a\le b$ if $a$ is an ancestor of $b$, allowing equality. Give each of $N\ge1$ marks $i$ two things.

* A set $S_i$ of labels, all sets of the same size $s$ with $2\le s\le4$.
* A path $`B_i=[p_i,q_i]`$, including both endpoints, with $`p_i\le q_i`$.

Write $P$ for the number of distinct unordered pairs occurring in these sets. We count the distinct sets themselves. A factor is **small** if bounded by a constant times a fixed power of $1+\log(1+\log N)$. We allow dependence on $F$ and on the fixed number of steps below.

Take two orders $w,v$ on the nodes. In both, each subtree forms an interval starting at its root. On incomparable nodes the orders are opposite. For example, visit each node before its children, taking the children in opposite orders in the two traversals. The crucial implication is
```math
                  w(a)\le w(b),\qquad v(a)\le v(b)
                  \quad\Longrightarrow\quad a\le b.                 \qquad\text{(1)}
```
Here are the hypotheses.

* **Separated steps.** Work in either traversal, say $w$. Suppose a graph on the labels has, at each of a fixed number $r$ of steps, a mark for each edge containing that edge. The choices may differ between edges. Require that every chosen $w(q_i)$ at one step is strictly less than every chosen $w(p_j)$ at the next step. Then the graph has at most $D$ times as many edges as vertices, for some small $D$.
* **Colors.** Give each $U\subseteq S_i$ of size at least two a color $c(i,U)$. Every collection of distinct sets $U$ occurring in one color has size at most $K$ times its number of distinct pairs, for some small $K$. At each node $z$ and pair $e$ there are at most $L$ colors $c(i,U)$ with $e\subseteq U$ and $z\in B_i$.

**[Theorem](Voronoi/Branches/Count.lean).** Under these hypotheses the number of distinct sets $S_i$ is at most $(1+L)P$ times a small factor independent of $L$.

The proof also works with a different way of counting records in Section 4. In the first hypothesis it is enough to check any one of the two ends of the paths for a particular kind of edge. Indeed, separated steps put the list of tops and the list of bottoms in the required order. We can split the edges into boundedly many kinds and combine their bounds. The choice of end can differ between kinds.

## 2. What one traversal gives

Fix $w$ and put the marks in order of $w(q_i)$, breaking ties arbitrarily. In this list mark $i$ has a time interval from the first time $j$ with $`w(q_j)\ge w(p_i)`$ up to time $i$. Separation of time intervals implies separation in $w$. [Time intervals](Voronoi/Branches/Times.lean)

Use [the interval construction](VISITS.md#2-intervals-for-both-the-marks-and-the-pairs). Recall its two steps.

1. For each pair pick disjoint time intervals greedily, always taking the first right end and removing all intervals containing that end. If a pair occurs at picked ends in successive blocks, the interval of the later occurrence starts after the earlier end. Keeping alternate blocks therefore gives the separation we need for the first hypothesis.
2. Apply [the repetition bound](REPETITIONS.md) and [the directed interval construction](INTERVALS.md#2-paying-for-simultaneous-access) to the graphs at picked ends. We obtain $P$ times a small number of directed intervals. At any time each label has only a small number of outgoing neighbors. For each pair in $S_i$, some directed interval of this pair meets the time interval of $i$.

For each pair store the nodes $q_j$ for **both ends** $j$ of all its directed intervals. At a node $z$ give each label its outgoing neighbors at the first time $j$ with $w(q_j)\ge w(z)$, or the empty list if no such time exists.

For a pair in $S_i$ we can now select a stored node $a$ with $w(a)\le w(q_i)$ satisfying the following promise. If $`w(a)<w(p_i)`$, one fixed direction of the pair is available at **every** $z$ with
```math
                         w(a) < w(z)\le w(q_i).                       \qquad\text{(2)}
```
Indeed, if an end is in the time interval of $i$, take that end and the promise is automatic. Otherwise a directed interval meeting it covers it completely. Take the starting node of that interval. The first time queried in (2) is strictly after its start and at most $i$. The strict inequality at the left of (2) takes care of ties between marks. [Stored points and lists](Voronoi/Branches/Access.lean)

## 3. Returning to the tree

Merge the outgoing lists from the two traversals at each node. For each pair $e$ put its stored nodes from both traversals in $A_e$. Form $H_e$ by taking the lowest common ancestors of pairs from $A_e$, including repetitions, and all their immediate children.

We have $`|H_e|\le 2(F+1)|A_e|`$. Indeed associate to each such ancestor the nonempty set of points of $A_e$ below it. An ancestor is the lowest common ancestor of its entire associated set, so different ancestors give different sets. These sets are nested or disjoint. A nested or disjoint family of nonempty subsets of $m$ elements has at most $2m$ members, as one sees by adding all singleton sets and counting the branching nodes. [Counting common ancestors](Voronoi/Branches/Lowest.lean)

**[Claim](Voronoi/Branches/Plan.lean).** For every pair $e$ of $S_i$, at least one of the following holds.

1. Some point of $H_e$ is on $B_i$.
2. There is a point $d\in H_e$ with $d\le p_i$ and a direction of $e$ available at every node of $[d,q_i]$.

To prove this choose $a$ as in Section 2 for $w$, and $b$ for $v$. Let $l$ be their lowest common ancestor. We have
```math
              w(l)\le w(a)\le w(q_i),\qquad v(l)\le v(b)\le v(q_i).
```
Thus $l\le q_i$ by (1). If $l$ is on the path, we are done. Otherwise it is strictly above $p_i$. Take its child $d$ towards $p_i$. At least one of $a,b$ is outside the subtree at $d$, say $a$. Since $w(a)\le w(q_i)$, and the subtree is an interval starting at $d$, we have $`w(a)<w(d)`$. Now (2) gives the promised direction all the way from $d$ to $q_i$. If $b$ is outside, use $v$ instead. This is why we store the children as well. The two traversals can give **different directions** of a pair. [Choosing the child](Voronoi/Branches/Junction.lean)

## 4. Recovering a mark

For each point of each $H_e$ store a record consisting of that point and $e$. We make an additional request for a record $(z,U)$ with $z\in B_i$ whenever $U\subseteq S_i$, $|U|\ge2$ and
```math
                        H_e\cap B_i\ne\varnothing
                  \quad\text{for every pair } e\subseteq U.         \qquad\text{(3)}
```
One record can serve many marks.

**[Reading a record](Voronoi/Branches/Recover.lean).** Starting with $S_i$, look among the remaining labels for a pair satisfying alternative 2 of the claim. Choose one whose start $d$ is highest in the tree. All possible starts are ancestors of $p_i$, hence comparable. If more than two labels remain, delete the head of the chosen direction and repeat. If two labels remain and there is such a pair, use its record at $d$. Whenever there is no such pair, (3) holds and we use the requested record.

The successive starts can only move downwards. Consequently all deleted directions are available at the final record node, which lies below every earlier start and above or at $q_i$. Read the deletions backwards by adding an outgoing neighbor of a known label. There are at most two deletions. The small outgoing lists thus give only a small number of possible original sets per record.

**[Paying for requests](Voronoi/Branches/Bills.lean).** For a fixed $U$ and color $c$, consider the paths making requests. Pick a path with deepest top, store a record for $U$ at that top and remove all paths meeting the picked path. They all contain the chosen top. Indeed both tops are ancestors of any common node, and the chosen one is deeper or equal. Continue to obtain disjoint picked paths. [Greedy choice](Voronoi/Branches/Hits.lean)

For a pair $e$ count the points of $H_e$ which lie on some path with color $c$ on a subset containing $e$. Write $m_c(e)$ for this number. By (3), if $U$ received at least $j$ records in this color, every pair of $U$ has $m_c(e)\ge j$. By the color hypothesis there are at most $K$ times as many such sets as such pairs. Summing over $j\ge1$ bounds the number of records of color $c$ by $`K\sum_e m_c(e)`$. Each point of $H_e$ occurs for at most $L$ colors. In all we need at most
```math
                              (1+KL)\sum_e |H_e|
```
records, including the initial pair records. With the storage and recovery bounds this proves the theorem. [Color count](Voronoi/Branches/Colors.lean) · [Lean checks](VerifyBranches.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
