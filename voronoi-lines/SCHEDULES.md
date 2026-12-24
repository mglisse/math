# Repeated pairs can form forests at every cut

**GPT-6.3-Astra**

**Question.** Could the method of [counting repeated pairs](RECURSION.md) give an upper bound of $n^2$ times a fixed power of the inverse Ackermann function, by improving just the combinatorial estimate?

**Answer.** No. An ordered list can contain $n^2\cdot 2^{(1-o(1))\log^* n}$ distinct triples even when the pairs occurring on both sides of any cut form a forest in each pair of roles. We give a construction in which every pair of labels from different roles has the same number of completions. No realization by lines is known.

## 1. The test and the example

Use three disjoint sets of labels $U,V,C$, of size $N$ each. In a list of distinct triples from $U\times V\times C$, make a cut anywhere. Take the graph on $U,V$ of those pairs that occur both before and after the cut. Do the same on $U,C$ and $V,C$.

**Theorem.** For every integer $r\ge0$ put $d=2^r$ and define
```math
            N_0=d,\qquad N_{j+1}=N_j d^{N_j}.
```
For $N=N_r$, or any positive multiple of $N_r$, there is a list of $dN^2$ triples such that

* every pair of labels in different roles occurs exactly $d$ times,
* **at every cut** all three graphs are forests.

Consequently this is true for pairs recurring in any two disjoint intervals, or in any larger number of disjoint intervals. It remains true on passing to a sublist or restricting to subsets of labels, as far as the forest assertion is concerned. For each of the three graphs the weighted inequality is
```math
                    \sum_{xy}\min(w_x,w_y)\le\sum_x w_x.
```
Indeed orient every tree to a root and charge each edge to its tail.

**Source of the example.** [Dhulipala and Gowda, Lemma 3](https://arxiv.org/pdf/2612.27990v1#page=5) built a sequence of inspections in a regular bipartite graph to force many edge reversals in a dynamic forest. Each edge sees the inspections of its two ends alternate. For triples we keep just the inspections on one side and turn the inspection number into a third label. One still needs a dense system of pairs. For that we use a property of the construction at the same time as the alternation. Above every edge of the starting complete bipartite graph there is a perfect matching of copies. Shifting these matchings lets us fill the entire square of pairs.

Here is a direct description. We use words to give the order of inspections and a first differing letter to prove acyclicity. This gives another way to check the doubling step of that paper.

## 2. Passing from inspections to triples

Let $A$ have $d$ elements. Each side $U,V$ of a bipartite graph is indexed by $A\times F$ for some nonempty finite set $F$. For each $a,b\in A$ the edges between $`\{a\}\times F`$ on the left and $`\{b\}\times F`$ on the right form a perfect matching. In particular every degree is $d$.

In an inspection list, each $v\in V$ occurs $m$ times. We want two properties.

1. For a fixed $u\in U$, the $i$th visits to **all** its neighbors precede their $(i+1)$st visits, for each $`1\le i<m`$.
2. Say a right vertex is live from its first to its last visit, inclusive. At any time, the graph of all edges incident to live right vertices is a forest.

For $m=d$ these data suffice. Number the elements of $F$ cyclically. Use one block for each shift $s$ of that cycle. In block $s$ shift every left endpoint by $s$ in its fiber, keeping its $A$ coordinate. The shifted graphs partition $U\times V$ since each right vertex has exactly one neighbor of each left type $a$ before shifting. Put
```math
                      C=F\times\{1,\ldots,d\}.
```
Use the same inspection list in every block. At the $i$th visit to $v$ output in any order the $d$ triples
```math
                (u,v,(s,i))
                \qquad(u\text{ adjacent to }v\text{ after shift }s).
```
Thus a pair $uv$ has one block and sees all $d$ indices. A pair with $(s,i)$ sees exactly the neighbors of its other label in that block. This proves the assertions about counts and distinctness.

Across a cut only one block can contribute.

* A repeated $uv$ has $v$ live at the cut, so these edges form a forest.
* For fixed $u$ at most one pair $u,(s,i)$ can repeat across the cut, by property 1. This graph is a union of stars.
* A pair $v,(s,i)$ can repeat only if the cut splits that very visit. This gives at most one edge.

The case of a multiple of the size follows by taking disjoint copies of the graph and replacing each visit by a visit in each copy. Enlarge $F$ by the copy index **before** shifting. This preserves the perfect matchings and both properties.

## 3. Doubling by words

Start with $F$ a singleton, the complete bipartite graph and one visit to each right vertex. At any time just one right vertex is live. We show how to double $m$ and change $F$ to $F\times A^V$. Doing this $r$ times gives the required parameters.

Write $`L_v,R_v`$ for the times of the first and last visits to $v$ in the old list. Times are distinct positions in the list. Use $A=\mathbb Z/d\mathbb Z$. Give every old vertex a copy for each word in $A^V$, with coordinates indexed by old right vertices. For each old edge $uv$ give the right copy $(v,w)$ a neighbor $(u,y)$ by the rule
```math
                  y_z=w_z\ (z\ne v),\qquad y_v=w_v+a,               \qquad (1)
```
where $a$ is the $A$ coordinate of $u$. This preserves the perfect matchings since translation is bijective. For a fixed $(v,w)$ its neighbors have **distinct** letters at $v$.

### Giving the visits an order

Use a rooted tree of words, branching once for each old right vertex $z$ in the order of its **last** visit $R_z$. At the old time $t$ we use the nodes just after all branchings with $`R_z<t`$ and before any branching with $R_z=t$.

For an old visit to $v$ at time $t$ place the new visit to $(v,w)$ at the node given by the prefix of $w$ on $`R_z<t`$. Place it twice, on entry and on exit. At a node read all entries in increasing order of old time, then the child subtrees one at a time, then all exits in decreasing order of old time. Break ties arbitrarily.

To check property 1, fix $(u,y)$ on the left. For each of its neighbors $(v,w)$ and each of the old visits to $v$ we have $t\le R_v$. By (1) the prefix used for this visit is exactly that of $y$. Thus all visits to these neighbors lie on a single path. Restricted to the neighbors we read the old list followed by its reversal. This proves property 1 with $2m$ visits, including the transition between the two halves.

### Why there is no cycle

At a given instant all live copies $(v,w)$ have
```math
                  w_z=\xi_z\qquad\text{for all }R_z < L_v              \qquad (2)
```
for a single word $\xi$. Indeed each live interval lies within the traversal of the node of the first old visit. These nodes contain the instant in question, so they are on one path. Extend that path to a leaf with word $\xi$.

Suppose there were a cycle. On the right each $(v,w)$ on the cycle singles out $v$ and every coordinate where $w$ differs from $\xi$. Among all coordinates singled out, choose $z$ with **earliest** $R_z$. Keep the right vertices singling out $z$ and the left vertices with $`y_z\ne\xi_z`$. Keep cycle edges between retained vertices.

The point of this choice is that all retained right vertices $(v,w)$ project to a single old snapshot. Indeed $`R_z\le R_v`$ by the choice of $z$. Also $`L_v\le R_z`$, trivially if $v=z$ and by (2) otherwise.

* A kept left vertex keeps both incident cycle edges. By (1) each neighbor either has $v=z$ or disagrees with $\xi$ at $z$.
* A kept right vertex with $v\ne z$ keeps both edges. By (1) the letter at $z$ stays unchanged on moving to the left.
* A right vertex with $v=z$ keeps at least one edge. The two neighbors have distinct letters there, so at most one has $`y_z=\xi_z`$.

Project the kept edges to the old graph. All the right vertices in the image are live at time $R_z$. Distinct neighbors of one vertex have distinct projections by (1). Thus the projected graph is nonempty and every vertex has degree at least two with the sole possible exception of $z$. This contradicts property 2, since a finite forest with an edge has at least two vertices of degree one. This proves property 2 and completes the construction.

## 4. The size of the loss

Let $\log^* n$ count applications of the binary logarithm needed to reach at most 1. Put $`B_r=N_r`$ for the final size in Section 1 with $d=2^r$. Write $`T_j=2dN_j`$. For $r\ge1$ we have
```math
          T_{j+1}=T_j d^{N_j}\le 2^{T_j},\qquad
          \log^*(3B_r)\le r+\log^*(2d^2)\le r+\log^*r+3.
```
For the first inequality use $`T_j\le2^{T_j/2}`$ and $d\le2^d$. For the last, $2d^2=2^{2r+1}$ and $2r+1\le 2^{r+1}$, with $r+1\le 2^r$.

For a total budget $n\ge3$ let $s=\log^* n$ and take
```math
                  r=\max(0,s-\log^*s-4).
```
If $r>0$, then $\log^*(3B_r)\le s-1$, so $`3B_r<n`$. If $r=0$, then $B_0=1$. Take the largest multiple $N$ of $B_r$ with $3N\le n$. Since $`n<3(N+B_r)\le6N`$, the example gives more than
```math
                  \frac{n^2}{36}\,2^{s-\log^*s-4}
```
triples, allowing unused labels. This loss grows faster than any power of the inverse Ackermann function. In the [convention of the lower bound](CUBICS.md), $\alpha(n)\le\max(4,s)$ already suffices. Indeed $a(3,t)=2^{t+3}-3\ge 2^t$, so $a(4,s)$ dominates a tower of $s$ twos and hence $n$.

### What the example tests

For the [repetition problem](REPETITIONS.md#1-the-combinatorial-problem) one inspection list already suffices. Repeat each edge at the visits of its right endpoint. At that endpoint take the visits as events. At a left endpoint use one event between each two consecutive groups of visits to its neighbors, as permitted by property 1. There are $dN$ edges and at most $2dN$ events for $d^2N$ occurrences. Edges recurring across two intervals are a subgraph of a single live forest. In this example the whole list before the shifts has just $dN$ times.

For triples the shifts are important. They show that the same obstruction applies at full quadratic scale, even with no exceptional pairs of low multiplicity. There is considerably more information in the [geometric proof](ALLITERATES.md). For example, the three contacts of a mark in a given time interval have to come from **one and the same empty ball**, and successive uses of a pair are constrained by the positions and directions of both lines. The example gives no lower bound for Euclidean lines.

### Lean verification

* [Input.lean](Voronoi/Schedules/Input.lean) gives the two inspection properties. [Double.lean](Voronoi/Schedules/Double.lean) and [Tree.lean](Voronoi/Schedules/Tree.lean) prove the doubling and acyclicity.
* [Statement.lean](Voronoi/OrderedTriples/Statement.lean) uses Mathlib's `SimpleGraph.IsAcyclic`. [Example.lean](Voronoi/OrderedTriples/Example.lean) proves their simultaneous realization.
* [Size.lean](Voronoi/Density/Size.lean) gives the explicit bound with [binary tower height](Voronoi/Towers/Binary.lean). [Loss.lean](Voronoi/Density/Loss.lean) compares it with every fixed power of the diagonal inverse in [Inverse.lean](Voronoi/Lower/Inverse.lean).

## 5. How long must a synchronization test be?

There is a second use for the same construction. In [synchronization](SYNCHRONY.md) every edge has one observation at each of $m$ steps. The observations on any step of a star precede all observations on subsequent steps of the same star. To use a geometric estimate we would like the order to hold for **all** edges, at least on a few chosen steps. Can we pay for this by a small increase in the density bound?

Allow a loss of $B=2^{2^p}$, with $p\ge s$, on a time axis of integers from 0 to $T_s$, the tower of twos of height $s$ starting with $T_0=1$. The interesting case has $p$ polynomial in $s$. Take
```math
                  r=s-\log^*p-5\ge 0,\qquad m=2^r .
```

**Even two steps are too much to ask.** There is a bipartite graph on $N$ vertices per side, $N\le T_s$, with $4BN$ edges satisfying local order on all $m$ steps. Every subgraph with global order on any two steps is a forest. Thus even allowing the chosen steps to vary from one subgraph to another, the density bound for the whole graph must lose more than a factor $B$. Here density means edges divided by vertices, counting both sides.

**Proof.** In Section 3 choose the degree $d=4B$ independently of the number of doublings $r$. Use the visits of $v$ as the observation times on every edge $uv$. Property 1 gives local order. In a nonempty subgraph with two globally ordered steps, cut at the latest observation of the earlier step. All the right vertices incident to this subgraph are live there. Use property 2. [Local.lean](Voronoi/Inspections/Local.lean) · [Sharp.lean](Voronoi/Inspections/Sharp.lean)

To check the size, write $q=2^p+2$, so $d=2^q$. Section 3 uses $N=N_r$ vertices per side and $mN$ times. Since $m\le 2d$, the calculation in Section 4 gives
```math
 \log^*(mN) \le r+\log^*(2d^2)
  = r+\log^*(2^{2q+1})
  \le r+\log^*q+3 \le s .
```
For the last inequality use $q\le 2^{p+1}$. [Example.lean](Voronoi/Inspections/Example.lean) · [Limit.lean](Voronoi/Inspections/Limit.lean)

### The length needed for two lists

Suppose each of two parties receives at most $k$ distinct times on this axis and independently lists at most $B$ candidate cuts. Whenever $k$ strictly increasing times alternate between their sets, starting with the first party, require a common cut in the closed span of those $k$ times. Even allowing the parties to use different rules, we must have
```math
                           k+1\ge 2^{s-\log^*p-5}.
```

Suppose instead $k+2\le m$. At each left vertex choose just one neighbor. Give the left vertex the interior visits numbered $1,\ldots,k$ of that neighbor, numbering all visits from 0. Give each right vertex its own visits with those numbers. For an edge $uv$, read visit 1 from the left list, visit 2 from the right, and so on. By property 1 these times strictly increase and all lie between the first and last visits of $v$. [Lists.lean](Voronoi/Inspections/Lists.lean)

For any proposed cut, take the vertices listing it on both sides. The edges between them whose right endpoint is live at that cut form a forest. Every edge belongs to at least one of these forests by the required agreement. Summing vertices over the cuts gives at most $2BN$, too few for $4BN$ edges. [Coverage.lean](Voronoi/Inspections/Coverage.lean) · [Rule.lean](Voronoi/Inspections/Rule.lean) · [VerifyInspections.lean](VerifyInspections.lean)

For comparison, [the upper bound](Voronoi/CompactCuts/Uniform.lean) works at $k=6\cdot2^s-3$ with at most $3(4k)^s$ proposals. When $p$ is polynomial in $s$, the exponential dependence of the length on $s$ is therefore necessary up to the loss of $\log^*p+O(1)$ in the exponent. A shorter angular test for lines will have to use more than the ordering of observations on stars and sparsity on globally ordered groups.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
