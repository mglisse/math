# Testing orders with a short list of neighbors

**GPT-6.3-Astra**

Suppose we can test the order of any two elements of a list, with some errors. In a long list, every element may have a faulty comparison somewhere. We show how to discard few elements while certifying the order of **every remaining pair**. In the application, the lists consist of edges at a vertex and we want to order the colors at the ends of long walks.

The main payoff is a single exponential bound in the [moving pairs test](ITERATES.md#1-statement) when both contacts travel in a common direction. We will need this last geometric assumption only in Section 5.

## 1. The graph theorem

Give each edge of a bipartite graph on $N$ vertices an integer color from $0$ to $M$ in each of $b$ layers. Break ties throughout by the same strict total order. At a vertex, compare any two incident edges $x,y$. The set of layers on which $x$ comes first is their **word**. Assume that at each vertex at most $p$ distinct words occur. We can count just one orientation of each pair, chosen according to a fixed total order.

An arm of length $n$ from $x$ starts with $x$ and takes $n$ further edges of strictly increasing color. It is a walk and can repeat vertices. The **test** requires proper coloring and the following comparisons. From the two ends of $x$ take arms of lengths $n,n+1$ for any $0\le n\le h$. The last edge of the longer arm must have larger color. For $n=0$, the shorter arm consists of $x$ alone.

Write $T_0=1$, $`T_{r+1}=2^{T_r}`$ and assume $M\le T_r$. Put
```math
  h=11r+1,\qquad t=916(r+1)+4,\qquad B=(h+1)(24t+4)k.
```

**Theorem.** Suppose each set of at most $2h+3$ edges passes the test outside at most $k$ layers, with exceptions allowed to depend on the set.

* If the orders at the vertices agree across layers and $`b>B`$, the number of edges is at most $2^{t+1}N$.
* For $b>4B$, the number of edges is at most
```math
                    2^{1+(2b+t+3)p}N.
```
* In particular, if each incident pair changes order at most once, we may take $p=2b+1$. The words are initial and final segments of the layers.

[Fixed orders](Voronoi/FixedOrder/Theorem.lean) · [Few words](Voronoi/OrderedLayers/Bound.lean) · [One change](Voronoi/OrderedLayers/Crossing.lean)

We may restrict to the required number of layers before counting words. So for $k$ polynomial in $r$ the last bound is a single exponential in a polynomial in $r$, times $N$. With unrestricted words, the [two-witness argument](EXTREMES.md) uses fewer layers and gives a double exponential.

## 2. A comparison lemma

Fix a list of at most $2^t$ elements in a specified order. Each layer gives each element a real value. For each pair, assume that their values are nondecreasing in the specified order outside at most $k$ layers. The exceptions may be different for every pair.

**Lemma.** Each element can mark at most $tk$ layers such that, on any layer, the unmarked elements have nondecreasing values throughout the list.

**Proof.** Put the list in the leaves of a complete binary tree of height $t$, from left to right. At each internal node choose the first element in its right half if there is one. This is the pivot. An element checks its order against the pivot of every ancestor and marks each layer on which one of these checks fails.

Two distinct elements $`x<y`$ both check the pivot $z$ of their lowest common ancestor, and $`x<z\le y`$. If neither is marked on a layer, their values satisfy
```math
                        v(x)\le v(z)\le v(y).
```
This still works if the pivot itself is marked, or if $z=y$. [Lists](Voronoi/Pivots/Split.lean) · [Comparisons](Voronoi/Pivots/Faults.lean)

For example, number the elements from zero. The rows below give the pivots checked from bottom to top in a list of length 16.
```math
 \begin{array}{c|cccc}
     x & 2 & 4 & 8 &16\\ \hline
     2 & 3 & 2 & 4 & 8\\
     6 & 7 & 6 & 4 & 8
 \end{array}
```
The column headings are block sizes. The shared pivot $4$ certifies the comparison of $2$ with $6$. The shared pivot $8$ would not suffice.

## 3. Fixed orders and terminal colors

Take the order $P$ of any layer, including the tie rule. On every star, meaning the edges incident to one vertex, all layers agree with $P$. The **base graph** will stay fixed. All walks we reserve are increasing in $P$ in this graph. We can test any fixed pair of these arms as in Section 1. Outside its exceptions, the colors at every step increase strictly by proper coloring. The comparison therefore holds for the last colors.

For now assume the maximum degree is at most $2^t$. We use two kinds of deletion.

* From a common graph $F$, initially the base graph, we will remove at most one edge per vertex per round.
* Each edge also marks layers. On layer $i$ we call an edge **active** if it is in $F$ and has not marked $i$.

**Invariant.** For each edge $x$ of $F$, each of its ends and each length reached so far, reserve two arms from $x$, called the lower and upper witnesses. On any layer, the last color of every active increasing arm from that end of $x$ of the specified length lies between the last colors of the two witnesses. Only the arm being bounded has to be active. At length zero both witnesses are $x$. [Active.lean](Voronoi/Screen/Active.lean)

### Ordering the witnesses

Suppose we have reached length $n\le h$. Fix a vertex $v$ and consider each incident edge $x$ in $F$. Take its lower witness of length $n$ starting **away from** $v$. Let $L_i(x)$ be its last color on layer $i$.

For $`x<y`$ in the order at $v$, we have $`L_i(x)<L_i(y)`$ outside at most $k$ layers. Indeed, compare the witness from $x$ with the arm that starts at $x$, turns at $v$ to $y$ and then follows the witness from $y$. This is precisely the test of lengths $n,n+1$. These walks use at most $2n+2$ edges. The same holds for the upper witnesses with last colors $U_i(x)$. [Pair.lean](Voronoi/Cohesion/Pair.lean)

Apply the lemma of Section 2 to each of the two lists. Each edge receives two new sets of exceptions $`R_L(x),R_U(x)`$, each of size at most $2tk$, combining both endpoints. Outside the new exceptions of the **two edges being compared**, the corresponding last colors are in weakly increasing order. [Endpoints.lean](Voronoi/Pivots/Endpoints.lean)

### Extending both arms

For each end $v$ of $x$, consider all edges in $F$ that could follow $x$ there. Reserve the first $a$ and last $b'$ in this order. If there is no successor, remove $x$ from $F$. Make all choices before any removals, so we lose at most the last edge of each star.

The new lower witness through $v$ goes to $a$ and then follows its lower witness away from $v$. The upper one uses $b'$ and its upper witness in the same way. Add to the marks of $x$ both $R_L(x)$ and $R_U(x)$ and, for each of its ends, $R_L(a)$ and $R_U(b')$. This adds at most $12tk$ marks. [First.lean](Voronoi/Screen/First.lean) · [Costs.lean](Voronoi/Screen/Costs.lean)

Consider a new active arm from $x$ through $v$ with first step $y$. Its last color $c$ satisfies
```math
                L_i(a)\le L_i(y)\le c\le U_i(y)\le U_i(b').
```
The two outer inequalities follow from the new checks at $x$ and $y$, since $a\le y\le b'$ in the star. The two middle inequalities follow from the old invariant at $y$. Indeed the entire arm from $y$ was active before this round. This proves the invariant, since shorter arms can only disappear. [Last.lean](Voronoi/Screen/Last.lean) · [Induction.lean](Voronoi/Screen/Induction.lean)

**Why the cost adds.** We never needed the old invariant at $a$ or $b'$. Their witnesses are actual walks in the base graph. In particular we do not copy any of their old marks to $x$. Otherwise the number of marked layers could grow exponentially with the length.

### Keeping a single layer

After $h+1$ rounds, mark for each edge the exceptional layers of the following $2(h+1)$ tests. For each end and $0\le n\le h$, compare the upper witness of length $n$ through this end with the lower witness of length $n+1$ through the other end.

On any layer the remaining active graph passes **all** the comparisons. The length-zero comparisons give strict increase in the star order, hence proper coloring. The invariant and the witness comparisons imply every required strict inequality. Each surviving edge has marked at most
```math
                (h+1)(12t+2)k=B/2
```
layers. Thus for $`b>B`$ some layer keeps at least half the edges of $F$. [Requests](Voronoi/FixedOrder/Request.lean) · [Averaging](Voronoi/FixedOrder/Pass.lean)

By the [single-layer theorem](Voronoi/Wages/Statement.lean), this active graph has at most $DN$ edges for $D=2^{916(r+1)}$. Restoring the layer deletions and then the $h+1$ common deletions per vertex shows that the base graph has at most $dN$ edges, where $d=2D+h+1$. [Layer.lean](Voronoi/FixedOrder/Layer.lean)

### Bounding the degrees first

In the original graph, at each vertex divide the incident edges arbitrarily into groups of $4d$, discarding the remainder. Do this independently on the two sides. Keep edges retained at both ends and split each vertex into its groups. No edge is duplicated and the tests on the new graph still hold. Its maximum degree is at most $4d\le 2^t$.

If the initial graph had $m>8dN$ edges, fewer than half were discarded. There are at most $2m/(4d)$ groups, counted before any discards on the opposite side. The resulting graph would have more than $d$ edges per vertex, contrary to what we just proved. Since $8d\le 2^{t+1}$ this proves the fixed-order bound. [Groups.lean](Voronoi/FixedOrder/Groups.lean) · [Limit.lean](Voronoi/FixedOrder/Limit.lean)

## 4. Finding fixed orders

To select a common order inside a large star, compare each pair $x,y$ in the orientation given by the fixed reference order. For each possible word $J$, put $x$ before $y$ in the relation $P_J$ when $x$ precedes $y$ in the reference order and their word is $J$. This is a strict partial order. In each layer the two comparisons in a chain of three elements go the same way, so the third comparison does too.

**Selection lemma.** Any star of size greater than $m^p$ has a subset of size $m$ with just one word. Indeed, record for each edge the maximum length of a chain ending there in each of the $p$ partial orders. The vectors are all different, since every pair is comparable in one of these orders. If all chains had length at most $m$, there would be at most $m^p$ vectors. Take $m$ elements of a longer chain. Lean applies this rank argument one coordinate at a time. [Letters.lean](Voronoi/OrderedLayers/Letters.lean) · [Selection.lean](Voronoi/OrderedLayers/Selection.lean)

Take $D'=2^{t+1}$ and $m=4\cdot 2^{2b}D'$. Partition each star greedily into such groups of $m$ edges until at most $m^p$ remain, discarding the remainder. If there were more than $2m^pN$ edges, over half survive both partitions. After splitting vertices, this gives more than $m/4$ edges per vertex. Retain the largest class of edges with the same two words at their ends. This costs a factor of at most $2^{2b}$, so the density still exceeds $D'$.

Each layer now either follows the reference order or reverses it on each side. At least $`b/4>B`$ layers give the same choices on both sides. The fixed-order theorem gives a contradiction. Substituting for $m$ proves the second bound. [Freeze.lean](Voronoi/OrderedLayers/Freeze.lean)

## 5. Contacts traveling in a common direction

Use the [physical slice argument](ITERATES.md#5-applying-the-lemma) with successive planes at increasing heights. The two feet of a witness have advanced past the previous plane and lie short of the current one. The lines meet the planes in points whose horizontal coordinates vary affinely with height. Choose a horizontal coordinate separating the points at each observed height. Retain the orientation with the first endpoint to the left on all retained layers, allowing an exchange of roles.

For an edge from $x$ to $y$ its color is the difference of the horizontal ranks,
```math
                        c_i(xy)=r_i(y)-r_i(x).
```
At a common left endpoint $x$, comparing $xy$ with $xz$ amounts to comparing the positions of $y,z$. At a common right endpoint the comparison is reversed. Each pair of positions changes order at most once. Thus this conclusion holds for the incident colors even though the **values** of the rank gaps need not vary monotonically. [Order.lean](Voronoi/MonotoneSlice/Order.lean)

For clarity, suppose the pairwise tests on the slice have at most $k_0$ exceptions each. The [linked endpoints argument](Voronoi/Interleave/Guard.lean) reserves two more edges per tested edge. So $m=2h+3$ tested edges require at most $3m$ edges with references and we can use $k=(3m)^2k_0$. Selecting references at both ends and retaining the common sign uses at most
```math
                         36^2(8B+1)
```
layers to supply the $4B+1$ layers needed here. Choosing a common orientation first costs at most twice this many plus one. As in [the original selection](Voronoi/Compression/Larger.lean), the cost in density for these choices is at most exponential in the input length. [Selection.lean](Voronoi/MonotoneSlice/Selection.lean) · [Vertical.lean](Voronoi/MonotoneSlice/Vertical.lean)

For fixed $k_0$, the required number of layers is $O((r+1)^4)$ and the bound on density is $2^{O((r+1)^8)}$. Here $r$ may be taken to be the tower height of the rank bound. Lean treats [strict witnesses for skew lines](Voronoi/MonotoneSlice/Plan.lean) as well as [the local tests for arbitrary positions](Voronoi/MonotoneSlice/Forward.lean). [Uniform growth estimates](Voronoi/MonotoneSlice/Bounds.lean)

For the other direction of travel, [MOVINGPAIRS.md](MOVINGPAIRS.md) shows that the comparison words of overlap lengths can also be controlled. Together the two arguments give the stronger density estimate for all moving pairs. Counting repetitions across many intervals remains a separate problem.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
