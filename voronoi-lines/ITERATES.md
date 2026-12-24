# Iterated logarithms for the moving pairs test

**GPT-6.3-Astra**

**Result.** In the [moving pairs lemma](SLICES.md) and the [order lemma](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets), one can replace the power of the double logarithm by **any fixed number of successive logarithms**. The number of steps required is still constant. It depends on how many logarithms we want.

The [direct Lean theorem](Voronoi/Movers/Graph.lean) gives the moving pairs estimate, including a weighted version. The [order theorem](Voronoi/Alternation/Growth.lean) and [the colored graph theorem](Voronoi/Fast/Total.lean) can be used separately.

**Idea.** Follow two paths outwards from a common edge. A turn in one path limits how far the other path can have gone. We record a sequence of numbers at each vertex by following increasingly long edges. The records at adjacent vertices interlace. Over a long enough part of the sequence, the logarithms of certain gaps form new records with the same properties. This lets us repeat the argument.

## 1. Statement

Let $L_0(n)=\max(2,n)$ and $`L_{i+1}(n)=1+\log_2 L_i(n)`$. Fix any integer $r\ge1$.

**Moving pairs.** Take $n$ pairwise skew lines and a simple bipartite graph on them. Each edge has a strict nearest-pair witness against the labels of the graph in each step. At a step both feet of each witness have norms in one common positive interval. Each successive interval lies above 100 times the preceding one. For a sufficiently large constant number of steps the number of edges is
```math
                               O_r(n L_r(n)).
```
More generally, give each vertex $v$ a nonnegative integer weight $p(v)$. The sum of $\min(p(x),p(y))$ over all edges $xy$ is at most $`C_r L_r(n)\sum_v p(v)`$. Indeed, apply the unweighted result to the graph induced by weights at least $j$ and sum over positive integers $j$. For any such restriction all the witnesses still work.

The same conclusion holds for the **order lemma**, with its own parameter bounding the exceptions per test. In that case the constants can depend on that parameter as well.

These bounds concern the tests in [the proof for triples](DOUBLE.md#2-lists-paths-and-three-geometric-tests). Counting the different uses of a pair at different times is a separate problem.

We will prove the intermediate estimate $C n L_r(n)^C$ with $C$ depending on $r$ and the exception bound. Applying it with $r+1$ proves the stated estimate since every fixed power of $1+\log x$ is $O(x)$ for $x\ge2$.

## 2. A colored graph problem

Give a simple bipartite graph on $n$ vertices a fixed number $b$ of layers. On each layer color the edges by integers from 1 to $M$. A **fast walk of order $k$** is a walk of $2k$ edges whose successive colors satisfy
```math
          c_1 > c_2 > \cdots > c_k\lt c_{k+1}
                    \lt \cdots\lt c_{2k}\le c_1.
```
This is [Tardos's definition, pp. 11–12](https://users.renyi.hu/~tardos/locplan.pdf). His thinning theorem supplies examples, and [the inequalities on three edges](WALKS.md#2-a-sharp-bound-for-the-inequalities) already allow a double logarithm.

**Colored graph lemma.** For each $r$ there is an integer $k_0$ with the following property.

* For any two different adjacent edges the colors agree on only a bounded number of layers.
* For every specified walk of $2k$ edges with $2\le k\le k_0$, the walk is fast on only a bounded number of layers.

If $b$ is sufficiently large in terms of $r$ and these bounds, there are at most $C n L_r(M)^C$ edges. We can retain a fixed number of layers at the outset, so the final $C$ can be independent of any additional layers.

In particular, for a single proper edge coloring with no fast walk through order $k_0$, repeating the coloring gives this estimate. In this case the proof gives $`O_r(n L_r(M))`$ directly, since no words over several layers are needed.

### Selection rules

Here and below we may partition the edges into boundedly many parts, pay directly for $O(n)$ edges and retain a common positive fraction of the layers separately in each part. Constants in the cost may depend on the fixed $b$. The fractions retained will be independent of $b$. The number of selections is bounded in terms of $r$. In particular we may record a symbol from a fixed alphabet at each edge and layer, then require one common symbol on all retained edges and layers. For each edge choose a most frequent symbol and partition by that symbol and its set of layers.

Any fixed bounded list of walks and adjacent pairs passes its tests simultaneously outside boundedly many layers, by a union bound. More generally we may require all tests on a fixed bounded number of prescribed edges, since these support boundedly many walks of the specified lengths. Extra edges attached to an edge in a selection will always be fixed before asking for a successful layer.

At every vertex we use the order of its incident colors, breaking ties arbitrarily. Here are two useful selections, also valid for any specified strict local orders.

* **Larger edge.** At each vertex on one side choose a single incident edge which is later than each retained edge there on all retained layers. For a vertex of degree $d\ge2$, at least one of the two orders of each pair holds on at least half the layers. Thus some edge is later than at least $(d-1)/2$ others in these comparisons. Group those others according to the layer subset and keep a largest group at that vertex. This retains a positive fraction depending only on $b$ of its edges. Keep one common layer subset across the vertices by pigeonholing. Vertices of degree one cost at most $n$ edges. The same selection on the other side gives a larger edge at both ends. The references come from the graph before the selection.
* **A list at a vertex.** We can ask for any fixed number $t$ of distinct edges at a common vertex on a prescribed side, each with a smaller edge at its opposite end. Indeed reverse the first selection at the opposite ends. If fewer than $t$ edges remain at each vertex of the prescribed side, the original part cost $O_b(n)$ edges. We may instead ask for a larger edge at each opposite end. Choose the list and the extra edges, take one successful layer and only then put the list in order at its common vertex.

For the first rule one can either work on a part of maximum size or argue with a graph of density exceeding a suitable constant and allow constant losses. When using the second rule for a contradiction it is enough to find a single list. These choices do not require a successful layer for the whole graph.

## 3. Increasing sequences at vertices

We abstract the information supplied by the coloring. At each layer every vertex $v$ has an increasing sequence
```math
                       1\le p_1(v)\lt \cdots\lt p_h(v)\le M
```
of integers, and an order on its incident edges. Use $`e<f`$ for the comparison at their common vertex. At any successful test we require three properties at every index for which the displayed entries exist.

1. For an edge $xy$, we have $`p_i(x)<p_{i+1}(y)`$ in either direction.
2. If $`xy<zy`$, then $`p_i(x)<p_i(z)`$.
3. For an increasing walk $`xy<zy<zw`$ we have $`p_{i+1}(x)<p_i(w)`$.

In the last rule the first comparison is at $y$, the second at $z$. The roles of the sides are free. Any bounded set of edges is required to satisfy the properties outside a bounded number of exceptional layers, with the bound allowed to depend on the size of the set. We may require the first property on every retained layer of each part, by recording whether an edge passes that test and retaining the successful layers.

**Getting the sequences.** Choose $k_0=h+1$. Apply the larger-edge selection at both ends $h$ times, using the original colors for all comparisons. From each remaining vertex $v$ of positive degree take a fixed walk of length $h$. Start with its last selected larger edge and at each new vertex follow the larger edge chosen one round earlier. Each edge was present just before the round when it was chosen, so the next choice is available. The colors increase, starting above every remaining edge there, except possibly for ties. Record these colors as the $p_i(v)$. Discard the tie layers by the same selection as for property 1, applied to each edge and the two walks at its ends.

To verify a property, start with the listed walk of one, two or three edges from $x$ to its other end. Attach at $x$ the reversed initial segment of the walk chosen there, and at the far end a forward initial segment of its chosen walk. Use respectively the following numbers of extra edges.
```math
\begin{array}{c|c|c|c}
 \text{property}&\text{at }x&\text{at the far end}& k\\\hline
 1&i&i+1&i+1\\
 2&i&i&i+1\\
 3&i+1&i&i+2
\end{array}
```
Colors strictly decrease to the first original edge, then strictly increase. Failure of the desired comparison would give a fast walk. All the tests were on boundedly many prescribed edges. This proves the three properties with the required quantifiers.

## 4. Reducing the range of the integers

**Compression lemma.** Given sequences of length $h\ge2(h'+4)$ as above, one can obtain sequences of length $h'$ with the same three properties, with integers now bounded by
```math
                            2\lfloor\log_2 M\rfloor+6h+2.
```
Only the selection rules of Section 2 are needed.

The important point in this lemma is that the new numbers belong to vertices. Rounding a separate length on each edge would give no reason for the three properties to persist.

### Which interval contains which?

For each edge $e=xy$ set
```math
                    w_i(e)=|p_i(x)-p_i(y)|.
```
Use the selection rules to fix the signs of $`p_i(x)-p_i(y)`$ and the comparisons of successive widths $`w_i,w_{i+1}`$, the same for all edges on all retained layers. Here the role of $x$ is fixed. A zero sign is impossible in a part of large density, by property 2 on two adjacent edges at a successful layer.

Suppose $`p_i(x)>p_i(y)`$. Take an increasing walk
```math
                  e=xy,\qquad f=zy,\qquad g=zw
```
starting on this side. To obtain it, take two edges at $z$ with smaller edges at their opposite ends, order them as $`f<g`$ on a successful layer and use the smaller edge for $f$. Then
```math
              p_{i+1}(x)\lt p_i(w)\lt p_i(z)\lt p_{i+1}(y)
```
by property 3, the fixed sign and property 1. Thus the sign reverses at the next index. It alternates throughout. In particular at every index $`i<h`$, the interval from $p_i(x)$ to $p_{i+1}(x)$ is strictly inside that from $p_i(y)$ to $p_{i+1}(y)$ when $`p_i(x)>p_i(y)`$.

### Two increments

Use the same walk, starting on the side of the larger entry at index $i$. For the available indices we have
```math
\begin{aligned}
 w_{i+1}(e)-w_{i+1}(f)
      &=p_{i+1}(z)-p_{i+1}(x) > w_i(g),\\
 w_{i-1}(g)-w_{i-1}(f)
      &=p_{i-1}(w)-p_{i-1}(y) > w_i(e).
\end{aligned}                                                    \qquad (1)
```
The first line uses $`p_{i+1}(x)<p_i(w)`$ and $`p_{i+1}(z)>p_i(z)`$. The second uses $`p_{i-1}(w)>p_i(x)`$ and $`p_{i-1}(y)<p_i(y)`$.

There is no interior index at which $w_i$ is at least both neighbors. Otherwise (1) would give
```math
        w_i(e)\ge w_{i+1}(e) > w_i(g)\ge w_{i-1}(g) > w_i(e).
```
So either a nonincreasing prefix or a nondecreasing suffix has length at least $h/2$. We can use a nondecreasing sequence of length $H\ge h/2$. In the prefix case reverse the indices, replace $p$ by $M+1-p$ and reverse each incident order. This preserves all three properties, as seen by reading the walks backwards.

In fact for $1\le i\le H-2$ we can require
```math
                              w_{i+1} > 64 w_i .                  \qquad (2)
```
Record these comparisons as well. If one fails throughout a part, take 66 edges at $z$ on the side of the larger entry at $i$, with smaller edges at their opposite ends. On a successful layer let $f,g$ be any two with $`f<g`$ and take $e$ as before. Use the second line of (1) at $i+2$ and the first line at $i$ to get
```math
          w_{i+1}(g)-w_{i+1}(f) > w_{i+2}(e)
                        \ge w_{i+1}(e) > w_i(g).
```
Among the 66 edges take the minimum $W$ of $w_i$. It is attained at the last edge in the order at $z$ by property 2, since $p_i(z)$ is the larger entry. The 66 integers $\lfloor w_{i+1}/W\rfloor$ are distinct. The largest is at most 64 by failure of (2) at the last edge. This is impossible.

### Taking logarithms at the vertices

At index $i$ call the side of the **smaller** entry the outer side. Its intervals contain the intervals at the other ends of its edges. For a vertex $v$ on this side put
```math
                         B_i(v)=p_{i+1}(v)-p_i(v).
```
We may require, for every edge $uv$ at this vertex and $1\le i\le H-2$,
```math
                   w_{i+1}(uv)\lt B_i(v)\lt 3w_{i+1}(uv).         \qquad (3)
```
Indeed, record whether the inner interval has length at most half the outer one. If it is always longer than half, take two edges at $v$ with larger edges at their opposite ends. On a successful layer the two inner intervals are disjoint. Indeed, for $`e=uv<f=zv`$ use the larger edge $g=zw$ at $z$, giving $`p_{i+1}(u)<p_i(w)<p_i(z)`$. This contradicts the lengths. When the inner interval has length at most half, the two outside gaps $`w_i,w_{i+1}`$ have sum at least $B_i(v)/2$. Now (2) gives (3).

For $1\le i\le H-2$ and $v$ on the outer side at $i$ define
```math
                     a_i(v)=\lfloor\log_2 B_i(v)\rfloor+3(H-i).
```
The term linear in the index pays for the constant in (3). We have two strict comparisons whenever the indicated entries exist.

* On any edge $uv$, $`a_i(u)<a_{i+1}(v)`$, since $`B_{i+1}(v)>64 B_i(u)/3>16 B_i(u)`$.
* On an increasing walk $`xy<zy<zw`$, $`a_{i+1}(x)<a_i(w)`$. Here $x$ is on the outer side at $i+1$, hence has the larger entry at $i$. By the second line of (1) at $i+2$,
```math
              B_{i+1}(x)\lt 3w_{i+2}(xy)
                     \lt 3w_{i+1}(zw)\lt 3B_i(w).
```
  The floor of the logarithm can be larger by at most two.

Use the larger-edge selection once more, keeping the chosen edges as additional witnesses. For $`xy<zy`$ we then have $`a_j(x)<a_j(z)`$ at every available $j\ge2$. Indeed continue through the chosen larger edge $zw$ at $z$ and use
```math
                         a_j(x)\lt a_{j-1}(w)\lt a_j(z).
```
Testing the extra edges still costs only boundedly many layers.

### Filling the missing entries

For $2\le i\le H-3$ put
```math
 q_i(v)=
 \begin{cases}
     2a_i(v)+1&\text{if the entry at }i\text{ exists},\\
     2a_{i+1}(v)&\text{otherwise}.
 \end{cases}
```
At each vertex the $a$'s increase every two steps by using any incident edge twice. So $q$ is strictly increasing, including when two entries use the same $a$. We can ignore isolated vertices.

In each of the three properties either both entries being compared use the stated index of $a$ or both use the next index. Indeed they are on the same side at the same index or on opposite sides at consecutive indices. Thus all three properties follow from the strict comparisons just proved. The range is as claimed. There are $H-4\ge h'$ entries. This proves the compression lemma.

### Counting after compression

Choose $h$ large enough to compress $r$ times, ending with at least one entry. Thus $h$ is fixed in advance. At each stage the layer requirement is a fixed constant. More explicitly, on a bounded test set in the compressed graph the only added tests come from at most two larger edges per edge chosen in the preceding graph. All the lists used in the proof have fixed size. Working backwards through the finitely many selections therefore gives a sufficient initial number of layers. The remaining range is at most $`C_r L_r(M)`$.

Fix a vertex and record at each incident edge the first entry at its opposite vertex, on every retained layer. Two edges cannot have the same word by property 2 on one successful layer. Thus the number of edges at this vertex is bounded by a fixed power of the remaining range. Together with the linear costs and the bounded partitions, this proves the colored graph lemma.

## 5. Applying the lemma

### The order lemma

Use the [reference intervals of F.2](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets), stopping before the grouping by relative overlap. Rank the cuts as there. Select the same roles and the same type of overlap on a common list of layers, at constant cost. Containment costs only linearly many edges by the same two-edge argument.

In the crossing case color by the overlap length, an integer between 1 and $n^4$. At each successful test the coloring is proper. By [the two paths argument](WALKS.md#3-two-paths-from-a-common-edge), no tested walk is fast. For each fixed $k$ a walk and its references require at most $18k$ edges. As in F.2, simultaneous success on their subsets of size at most four suffices. Thus only boundedly many layers fail for each specified walk. Apply Section 2, using $`L_r(n^4)=O_r(L_r(n))`$ for $r\ge1$.

### Moving pairs

Use [Sections 1 and 2 of SLICES.md](SLICES.md). Opposite signs of the directions of travel give a separating plane, already handled by the order lemma. In the case with a common direction of travel we have orders of the vertices and signs on each layer. With $`a<b`$ write $[a,b]$ for an edge with these endpoints, and $\sigma_{ab}(c)$ for its sign at an interior vertex $c$. The rules on a successful test are
```math
\begin{aligned}
 a\lt c\lt d\lt b &\Longrightarrow
                   \sigma_{ab}(c)=\sigma_{ab}(d),\\
 a\lt c\lt b\lt d &\Longrightarrow
                   \sigma_{ab}(c)=-\sigma_{cd}(b)
\end{aligned}
```
when both $ab,cd$ are tested edges. Any fixed set of edges satisfies the rules outside boundedly many layers, by taking a union bound over the pairs. The color of an edge is the difference of the ranks of its two endpoints.

As in [Section 3 there](SLICES.md#3-a-reach-at-each-vertex), fix one role on the left and the other on the right, and choose a reference edge at each vertex longer than any retained edge there on the retained layers. These references can also be chosen by the larger-edge selection. The coloring is proper since the incident edges at a vertex all go the same way.

For $[a,b]$ write the references as $[t,b],[a,z]$ with $`t<a<b<z`$. Select a common sign $\tau=\sigma_{tb}(a)$ on all edges and layers. Then $\sigma_{az}(b)=-\tau$ on a successful test. We will use the following two rules for edges with a common end.

* For $[a,b],[a,d]$ with $`b<d`$ we have $\sigma_{ad}(b)=-\tau$, by the interleaving with $[t,b]$.
* For $[a,b],[c,b]$ with $`a<c`$ we have $\sigma_{ab}(c)=\tau$, by interleaving with the reference at $c$.

Reflection of the order and exchange of roles change the common sign to its negative on a successful test.

### Why there is no fast walk

Start at the edge of color $c_k$ and read toward the two ends of the proposed walk. This gives two arms of increasing colors, of lengths $k-1$ and $k$ after their common initial edge. At every step one arm extends to the right, the other to the left. The arms exchange these roles after the step.

Say that $x,y$ with $`x<y`$ are **linked** if every tested edge strictly containing $[x,y]$ has equal signs at $x$ and $y$. Endpoints of a tested edge are linked by the first sign rule.

At equal depths we maintain the following picture. The last two edges are
```math
                        [a,b],\quad [c,d],\qquad a\lt c\lt b\lt d,
```
and **$c,b$ are linked**. This implies that $a,d$ are linked too. Indeed any tested edge strictly containing $[a,d]$ has equal signs at $a,b$, at $b,c$ and at $c,d$. The picture holds after the first step, since $[c,b]$ is then the initial edge.

Now extend $[a,b]$ to $[a,u]$, with $`u>b`$. We claim $`u>d`$. The new edge has sign $-\tau$ at $b$, hence at $c$ by the link. If $u=d$, the common right endpoint with $[c,d]$ forces sign $\tau$ at $c$.

Suppose $`u<d`$. The reference $[t,u]$ has $`t<a`$ and sign $\tau$ at $a$. Since $[a,b]$ is strictly inside it, its sign at $b$ is $\tau$, hence also at $c$. But $[a,u]$ and $[t,u]$ both interleave with $[c,d]$. Both signs at $c$ must be the negative of the sign of $[c,d]$ at $u$, a contradiction.

Thus $`u>d`$. By reflection the extension of $[c,d]$ to the left must pass $a$ if present. The new inner endpoints are $a,d$, which we have already linked. This proves the induction. In the last step the longer arm finishes with an edge strictly containing the final edge of the shorter arm. Its color is larger, as required.

We have used just the walk and the references of its endpoints. This verifies the hypotheses of the colored graph lemma with $M\le n$. It completes the proof for moving pairs.

## 6. The Lean proof

The integer size function [`steps`](Voronoi/Agreement/Size.lean) iterates $m\mapsto 1+\lfloor\log_2 m\rfloor$, with value 1 at zero. [`Bound`](Voronoi/Agreement/Growth.lean) allows a fixed polynomial in the indicated iterate. [One more iteration](Voronoi/Recursive/Prices.lean) removes that polynomial.

* [`Movers.graph` and `Movers.weighted`](Voronoi/Movers/Graph.lean) state Section 1. [`meets`](Voronoi/Movers/Signs.lean) requires the nearest set to consist of exactly the two endpoints, and bounds the norms of the two projections. The sum in the weighted version is [`Cheap`](Voronoi/Timeline/Basic.lean).
* [`Fast.Proper`](Voronoi/Fast/Color.lean) splits the walk into [arms](Voronoi/Fast/Arms.lean) from its middle edge. Arm lengths $i,i+1$ correspond to order $i+1$. [`Fast.single`](Voronoi/Fast/Total.lean) handles one coloring. [`Fast.count`](Voronoi/Fast/Counts.lean) uses a common exceptional-layer bound for every set of at most `size r` edges. This formulation follows from the hypotheses of Section 2 by a union bound, since the size and maximum walk length are fixed before the exception bound is used.
* [The rules](Voronoi/Compression/Rules.lean) and [their derivation](Voronoi/Fast/Rising.lean) are Section 3. Section 4 goes from [increments](Voronoi/Compression/Increments.lean) and [growth](Voronoi/Compression/Growth.lean) through [the logarithmic comparisons](Voronoi/Compression/Logs.lean) to [iteration](Voronoi/Compression/Recursion.lean).
* [`Alternation.iterated`](Voronoi/Alternation/Growth.lean) applies the result to the order test. The two remaining applications use [the plane test](Voronoi/Alternation/Plane.lean) and [the linked endpoints](Voronoi/Interleave/Reach.lean). [`Interleave.finish`](Voronoi/Interleave/Cost.lean) only needs the pairwise tests and the common left-to-right orientation.
* [`Interleave.motion`](Voronoi/Interleave/Exact.lean) also gives the test used for arbitrary line positions. In this application each prescribed small set can lose boundedly many layers before its witnesses can be made strict. [The choice of layers](Voronoi/Interleave/Selection.lean) allows these losses to depend on the set.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
