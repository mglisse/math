# Making local orders agree

**GPT-6.3-Astra**

**The problem.** The [angular test](ANGULAR.md) uses several ranges of slopes about a single axis, and every edge must have a witness in each range. Comparisons of witnesses for edges sharing a line can be much easier than comparisons for disjoint edges.

**The result.** We obtain the required common intervals from these local comparisons. In [the application to changing aspect ratios](SCALES.md) the cost is a constant times a fixed power of $1+\log(1+\log n)$. [Lean proof](Voronoi/Synchrony/Angular.lean)

## 1. Intervals at a vertex

Consider times $`0,\ldots,2^h-1`$. A vertex with $k$ proposed times can prepare at most $`6k(2+\lfloor\log_2 h\rfloor)`$ possible cuts for $h\ge1$. The preparation works without seeing any of the neighbors' lists. For any two lists $A,B$ and any
```math
                  a\le b\lt c\le d,\qquad a,c\in A,\qquad b,d\in B,
```
the prepared lists have a common cut in $`(a,d]`$. A cut at $t$ puts times less than $t$ on its left. This is the [four-proposal lemma](ENDPOINTS.md#5-reconciling-two-lists-of-depths). [Proof in Lean](Voronoi/Synchrony/Choices.lean)

A graph has density at most $D$ if every restriction to $v$ vertices has at most $Dv$ edges. Each edge has $5b$ observations, one per step, where $b\ge 1$. Each observation occupies an interval of times, possibly a singleton. Assume that **at each vertex** all observations at one step finish strictly before all observations at the next step start. This only compares incident edges, including each edge with itself.

**Lemma.** Keep steps $`1,6,11,\ldots,5b-4`$. Suppose that any subgraph in which observations of every two edges on these steps are strictly ordered by the step has density at most $D$. Then the density of the whole graph is at most
```math
                  C_b D (1+\log h)^b .
```

**Proof.** Each nonisolated vertex proposes the earliest start at each step among the incident edges. Consider one edge. The proposal of either endpoint on any step is at most the finish time of this edge's observation, and either proposal on the next step comes strictly later.

Group the steps into blocks of five. We keep the observation on the first step of each block. Read proposals on the four remaining steps, alternating between endpoints. By the four-proposal lemma the endpoints can agree on a cut after the retained observation and at or before the finish of the fifth observation. Thus the cut is strictly before the next retained observation, if any.

Group edges by the resulting word of $b$ common cuts. For two edges with the same word, every retained observation of one ends before any later retained observation of the other starts. Apply the density bound to each group. In any restriction, a vertex is charged only for words prepared from its own list. There are at most $`C_b(1+\log h)^b`$ such words. Summation gives the lemma. [First times and blocks](Voronoi/Synchrony/Blocks.lean) · [Grouping](Voronoi/Synchrony/Graph.lean)

## 2. Simultaneous comparisons

The observations can have $k$ interval coordinates. Require local order in each coordinate and use $b$ cuts per coordinate. We keep the **same steps** throughout. The factor becomes $`C_{b,k}(1+\log h)^{bk}`$. Indeed we can prepare the lists independently and group by the tuple of words. [Several coordinates](Voronoi/Synchrony/Together.lean)

The times can be arbitrary real numbers. Rank the endpoints in each coordinate, using at most $`10bn^2`$ times for a graph on at most $n$ labels. Thus $h=O_b(1+\log n)$. The entire statement also works with weak inequalities. Before ranking, break ties by step, with earlier steps first. After finding a class in strict order by rank we have weak order in the original coordinates. [Ranking](Voronoi/Synchrony/Height.lean) · [Ordered coordinates](Voronoi/Synchrony/Intervals.lean) · [Ties](Voronoi/Synchrony/Weak.lean)

## 3. Application to the normals

We use [the common direction argument](BREADTH.md#4-a-common-direction-for-the-graph). Here is a sufficient local condition. Use the same small constants $c,\epsilon$ as there, and take a graph on at most $n$ lines. Each observation is a strict pair witness $X$ in a common coordinate system. Give it a number $`D_X`$ at least the diameter of its marked contacts. Require both line offsets to be at most $s$, and one of the tested contacts to have norm at most $s$, where $s$ is common and $`s\le\epsilon D_X`$. Write $`n_X`$ for the inward unit normal at that contact and $`r_X`$ for the radius. All oriented line directions are in a cap of diameter $c$, and likewise for the contact normals.

Fix a unit vector $V$ and write $`t_X=V\cdot n_X`$. For any earlier and later steps of **incident** edges require
```math
 \begin{aligned}
    \lfloor\log_2 r_X\rfloor &\le \lfloor\log_2 r_Y\rfloor,\\
    t_X-t_Y &\ge \max\{cD_X/(4r_X),\, 2c|n_X-n_Y|\}.
 \end{aligned}
```

**Claim.** With sufficiently many steps the graph has density at most a constant times a fixed power of $1+\log(1+\log n)$. The constants may depend on $c$.

**Proof.** Record the radius index as a singleton and use the interval
```math
                        [-t_X,-t_X+cD_X/(4r_X)] .
```
To record the norm comparison, fix a finite set of unit vectors $u$ such that every vector $Z$ has $`u\cdot Z\ge |Z|/2`$ for some $u$ in the set. Take, for instance, a net on the unit sphere with covering radius $1/2$. For each $u$ use the singleton
```math
                            2c\,u\cdot n_X-t_X .
```
All coordinates are weakly increasing at each label. By Section 2 it suffices to bound the density of a class where all coordinates are weakly increasing **across the whole graph**. For an earlier and a later retained observation this gives
```math
 \begin{aligned}
    r_X&\le 2r_Y,&
    cD_X &\le 4r_X|n_X-n_Y|,\\
    c|n_X-n_Y|&\le t_X-t_Y\le |n_X-n_Y|.
 \end{aligned}
```
For the lower bound on $`t_X-t_Y`$, take $u$ for $`Z=n_X-n_Y`$. The upper bound uses the unit length of $V$.

These are precisely the comparisons used for the common direction argument. In brief, pair up the retained steps, select a core pair and enough other pairs in separated annuli in the scalar coordinate $t$, and use a normal from the core as the axis. Repetition in the core controls how close both tested directions are to horizontal. The angular test gives constant density, as required. [Directional coordinates](Voronoi/Synchrony/Directions.lean) · [Inequalities](Voronoi/Synchrony/Signals.lean) · [Local test](Voronoi/Synchrony/Angular.lean)

The argument still uses one origin for measuring offsets and contact norms. Its benefit is that one may now use the shared winning line when proving the two displayed local hypotheses.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
