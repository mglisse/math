# Two witnesses for all increasing paths

**GPT-6.3-Astra**

**Result.** In an edge-colored bipartite graph, a fast walk compares two paths of increasing colors. We allow many colorings. A short walk may fail its comparison in a few of them, with different exceptions for every walk. We find a dense graph on copies of the vertices and **one coloring in which all the comparisons hold**. Only linearly many colorings in the walk length are needed per allowed exception.

**Idea.** For every possible first step, bound all the final colors by two witnesses. Split the choices at a vertex into groups on which the resulting intervals are disjoint and ordered in the same way across the colorings. The two outermost witnesses now suffice for the next length. A witness need no longer be present in the graph being counted.

## 1. Statement

Let $G$ be a bipartite graph on $N$ vertices. Each edge has a color from $0$ to $M$ on each of $b$ layers. Start with an edge $e$. From one of its endpoints take $t$ further edges and from the other take $t+1$ further edges. These are walks, allowed to repeat vertices. Require the colors on each arm to increase strictly from the color of $e$. For $t=0$ the last edge of the first arm is $e$.

The **comparison** requires the last color on the longer arm to exceed that on the shorter. Failure gives a [fast walk of order $t+1$](FASTWALKS.md#1-two-increasing-arms). We want the comparisons through $t=h$, and proper coloring, meaning distinct colors on any two incident edges.

**Input.** For every set of at most $2h+3$ edges, proper coloring and all the comparisons through $h$ hold on this set outside at most $k$ layers. The set of exceptions can depend on the edge set. One pair of arms uses at most $2h+2$ edges.

**Theorem.** Let $T_0=1$, $`T_{i+1}=2^{T_i}`$ and $M\le T_r$. Take $h=11r+1$. Then
```math
                  b>16(h+1)k
       \quad\Longrightarrow\quad
            |E(G)|\le N\cdot 2^{2^{(r+1)(12b+950)}} .
```
See [Theorem.lean](Voronoi/Extremes/Theorem.lean). One may keep just the required number of layers before applying the theorem.

**What changes.** The [previous estimate](FASTWALKS.md#5-counting-with-several-layers) gives a better density at the same $b$ when it applies. It needs exponentially many layers in $r$ per exception, and tests sets of exponentially many edges. This matters when the graph represents pairs of lines seen together at many separated scales. Each extra layer requires another observation on every pair. In particular a selection of $b$ observations from a list of intervals can take exponentially many intervals in $b$.

The improvement comes from using the [single-layer theorem](Voronoi/Wages/Statement.lean) only **after** resolving the exceptions. We give that reduction for any walk length. Let $D$ be a bound on the density, the number of edges divided by the number of vertices, for one layer with all comparisons through $h$ and proper coloring. We show how to obtain a bound in terms of $D,b,h$.

### A consequence for the geometric tests

In the two [applications to moving pairs](LOGSTAR.md#2-how-many-observations-of-a-moving-pair), the exceptions for a test on $m$ edges are bounded by a constant times $(m+1)^4$, including the use of reference edges. Taking $m=2h+3$ gives $k=O((r+1)^4)$, so $O((r+1)^5)$ layers suffice at this stage. The resulting density is at most $2^{2^{O((r+1)^6)}}$. The costs of getting the observations and counting repeated pairs are separate.

## 2. Splitting vertices

We can delete edges and **split a vertex** by dividing its incident edges among several copies. We never duplicate an edge. A walk in the new graph still projects to a walk in the original one. Write
```math
            L_b(d)=2\big(4\cdot 2^{2b}d+1\big)^{2^b}.
```

**Splitting lemma.** On each side of the graph and on each layer, give a strict partial order on the edges. Suppose the density exceeds $L_b(d)$. There is a graph obtained by deletions and splits of density greater than $d$ with the following property.

* On each side there is a fixed set of layers. On every layer in that set, the edges at any vertex on that side form a chain. On every other layer, they form an antichain.
* Each new vertex of positive degree still has a named group of at least two edges incident to its original vertex. Its current incident edges belong to this group. The same chain and antichain assertions hold on the entire group, including any removed edges.

The second assertion will let us reason about a layer even if some vertices have fallen to degree one. The order can depend on the side. At each application we can use fewer than $b$ layers. [Common.lean](Voronoi/Homogeneous/Common.lean)

**Proof.** In a strict partial order on more than $m^2$ objects there is a chain or antichain of size greater than $m$. Indeed assign to each object the length of a longest chain ending there. Equal lengths form an antichain. Iterating over the layers, more than $(m+1)^{2^b}$ objects give a subset of more than $m+1$ which is a chain or an antichain on each layer. [Chains.lean](Voronoi/Homogeneous/Chains.lean) · [Several.lean](Voronoi/Homogeneous/Several.lean)

Put $m=4\cdot 2^{2b}d$ and $H=(m+1)^{2^b}$. At each vertex separately extract disjoint such groups while more than $H$ edges remain. Give each group its own copy of this vertex. Discard edges unassigned at either end. Writing $A$ for the original number of edges, we have lost at most $HN\lt A/2$. For $d\ge1$ we created at most $2A/m$ copies.

Group the surviving edges by the two subsets of layers on which their respective ends use chains. Keep a largest class. It has more than $A/(2\cdot2^{2b})$ edges and therefore density greater than $d$. For $d=0$ it suffices that a nonempty class remains. [Divide.lean](Voronoi/Homogeneous/Divide.lean) · [Two.lean](Voronoi/Homogeneous/Two.lean) · [Sides.lean](Voronoi/Homogeneous/Sides.lean)

### Freezing the incident orders

On each layer break ties in the colors using one fixed total order of the edges. Compare two edges by the strict partial order requiring both that fixed order and the order on this layer. In a chain these orders agree, and in an antichain they are opposite. After one splitting lemma the two sides each have a fixed agreement pattern. Keep a largest class of layers with the same two bits, at least $b/4$ layers.

Take the order $P$ of the edges on any one of these layers, with ties broken. Now **each pair of incident edges has the same order** on all the remaining layers. We call this new graph the base graph. In the rest of the proof every increasing walk is in the order $P$. On a layer where its tested edges are properly colored, this means strictly increasing colors. [Initial.lean](Voronoi/Cohesion/Initial.lean)

## 3. Two witnesses

Start at an edge $e$ and specify the endpoint at which to take the first further step. By an arm of length $t$ we mean an increasing walk taking $t$ further steps. The first step must use the specified endpoint. Write $c_i(f)$ for the color of $f$ on layer $i$.

**Invariant.** For every remaining $e$, either starting end and each length up to $t$, we have two fixed arms in the base graph. If their final edges are $l,u$, then on every retained layer $i$,
```math
                  c_i(l)\le c_i(u).
```
Every arm of this length in the **current** graph has last color in that interval.

We start at $t=0$ with $l=u=e$. If we discard layers, discard edges or split vertices, the invariant persists for the old lengths. In particular there is no need to change a witness if one of its edges disappears. [Windows.lean](Voronoi/Terminals/Windows.lean)

**Extension lemma.** For $0\le t\le h$ we can extend the invariant to length $t+1$ at the cost of at most $2k$ layers and a change of density threshold from $d$ to $L_b(d+1)$. That is, starting above the latter density we finish above $d$.

**Proof.** Suppose a first step leaves a vertex $v$ along $f$. After that step we have $t$ further steps starting at the other end of $f$. Use the two witnesses of length $t$ there, with last edges $`l_f,u_f`$. On layer $i$ give the choices at $v$ the strict partial order
```math
      f\prec_i g
          \quad\Longleftrightarrow\quad
      f \lt _P g \quad\text{and}\quad c_i(u_f)\lt c_i(l_g).
```
Transitivity uses $`c_i(l_g)\le c_i(u_g)`$. On a given side the formula also works for unrelated edges, since we know which end of each edge to use.

**Why two choices at a vertex are usually comparable.** Let $f \lt _P g$ at $v$. Start at $f$ itself. At its end away from $v$ use the upper witness of length $t$. At $v$ take the step to $g$, then the lower witness of length $t$ at its far end. These form one comparison in the base graph. In particular the paths in this comparison were fixed before testing any layers. We have
```math
                         c_i(u_f)\lt c_i(l_g)
```
outside at most $k$ layers. See [Pair.lean](Voronoi/Cohesion/Pair.lean).

Apply the splitting lemma with target density $d+1$. On each side pick **one** named group and just two edges in it. There are at most $k$ layers where these edges are incomparable, so at most $k$ antichain layers for that entire side. Discard these layers on both sides. Every current vertex now has its incident intervals disjoint and ordered by $P$ on every remaining layer. [Separate.lean](Voronoi/Terminals/Separate.lean) · [Layers.lean](Voronoi/Terminals/Layers.lean)

At each vertex mark the last incident edge in order $P$. For every unmarked edge $e$ take the first and last possible steps at each end, **before** deleting the marked edges. There is at least one choice. Follow the first choice by its lower witness and the last by its upper witness. All other final colors must lie in this interval. Delete all the marked edges, at most one per vertex, leaving density greater than $d$. This proves the extension. [Continue.lean](Voronoi/Terminals/Continue.lean) · [Descent.lean](Voronoi/Terminals/Descent.lean)

## 4. A single layer and the numerical estimate

After $h+1$ extensions more than $2(h+1)k$ layers remain, since we started this stage with at least $b/4$. For each edge $e$ choose a layer as follows. For each of its two ends and each $0\le t\le h$, take the upper witness at that end for length $t$ and the lower witness at the other for length $t+1$. The last colors pass the comparison outside at most $k$ layers. There are $2(h+1)$ such requests. Some layer passes all of them. By the invariant, **every** required comparison starting at $e$ on that layer now holds. [Request.lean](Voronoi/Extremes/Request.lean) · [All.lean](Voronoi/Extremes/All.lean)

Keep a largest class of edges with the same chosen layer. The comparisons at $t=0$ give proper coloring and show that the colors induce $P$ on incident edges. Hence all the required comparisons hold for increasing colors. This graph has density at most $D$, so before selecting the layer we had density at most $bD$. [Pass.lean](Voronoi/Extremes/Pass.lean)

### The cost of the subdivisions

Starting at $x_0=bD$ put $`x_{j+1}=L_b(x_j+1)`$. By the extension lemma and the initial freezing of the incident orders, the original density is at most
```math
                            L_b(x_{h+1}).
```
This proves the reduction without any hypothesis on how fast the color range decreases under compression. [Single.lean](Voronoi/Extremes/Single.lean)

For the theorem take $h=11r+1$ and $D=2^{916(r+1)}$ by [the single-layer bound](FASTWALKS.md#5-counting-with-several-layers). Each subdivision raises the **second logarithm** by at most $b+3$ in the following precise sense. If $b\le i$ and $x\le 2^{2^i}$ then
```math
               L_b(x)+1\le 2^{2^{i+b+3}}.
```
Indeed the expression inside the power defining $L_b$ is at most $2^{3+2b+2^i}$. It remains to use
```math
           2+(3+2b+2^i)2^b\le 2^{i+b+3},
```
which follows from $b\le i\lt 2^i$.

Start with $i=b+916(r+1)$, so even $x_0+1\le2^i$. Apply the estimate $h+2$ times. The final parameter is
```math
             b+916(r+1)+(11r+3)(b+3)\le(r+1)(12b+950).
```
This proves the stated inequality. [Price.lean](Voronoi/Extremes/Price.lean)

### Lean

[VerifyHomogeneous.lean](VerifyHomogeneous.lean) checks splitting. [VerifyCohesion.lean](VerifyCohesion.lean) and [VerifyTerminals.lean](VerifyTerminals.lean) check the fixed orders and extensions. [VerifyExtremes.lean](VerifyExtremes.lean) checks the reduction, the bound for any fixed number of compressions and the displayed theorem.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
