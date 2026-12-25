# Repeated pairs with an order at each copy

**GPT-6.3-Astra**

Suppose we observe the same pair many times. At each end there are events separating these observations. We would like to select several observations and group the pairs in such a way that all their first observations precede all their second observations, and so on. The [global version](STAIRCASE.md) pays a double exponential in the iterated logarithm.

Here we ask for order only among the pairs **meeting at each vertex**. We allow several copies of a vertex, each with its own order constraints. If the sparse graph test works with this freedom, then the counting loss is a **single exponential**, even for a growing number of steps.

The key combinatorial question is how to choose several cuts on each of two lists of ranks. A cut at one end may have a completely different rank from its counterpart at the other end. We want them to split the **same observations**. Two paths in binary trees suffice to find the required cuts.

## 1. The local repetition theorem

A name $e$ specifies two labels $`x_e,y_e`$, one on each side. Different names may specify the same pair. Each name has a set of observation times in a linearly ordered set. Each label has a list of event times. Between any two observations of the same name there must be an event at **each** label, counting both boundary times. The events at the ends need not coincide. Write

* $P$ for the number of names,
* $W$ for the total length of the event lists,
* $N$ for an upper bound on the length of any one such list.

**Local test with $k+1$ steps.** Take any finite bipartite graph on copies of the labels. Give each edge a name joining its two labels and allow a name to occur at most once at each copy. Parallel edges with different names are allowed. On each edge choose $k+1$ observations of its name. For a fixed name and a fixed step, require different edges to use different observations. For every $i\lt j$, at every copy, each observation on step $i$ there must precede every observation on step $j$ there. Assume any such graph has at most $D$ times as many edges as vertices. [Definition](Voronoi/LocalWindows/Word.lean)

**Theorem.** For $k\ge 1$ and $s=\log^*(4N)$ the total number of observations is at most
```math
                  2^{O((s+1)k\log_2(k+2))}(P+DW).                   \qquad (1)
```
The constant in the exponent is absolute. Here $\log^*m$ is the least $r\ge0$ for which $m\le T_r$, with $T_0=1$ and $`T_{r+1}=2^{T_r}`$.

In particular for $k$ polynomial in $s+2$, the loss is at most $2^{(s+2)^C}$ for some constant $C$. The [Lean theorem](Voronoi/LocalWindows/Sizes.lean) gives an explicit multiplier. [VerifyLocalWindows.lean](VerifyLocalWindows.lean) · [VerifyRankWords.lean](VerifyRankWords.lean) · [VerifyTwinPaths.lean](VerifyTwinPaths.lean)

**Scope.** The hypothesis is stronger than sparsity on common time intervals. In the [inspection example](SCHEDULES.md#3-doubling-by-words), take one vertex over each label, one edge per name and all the visits. They are ordered at each vertex and the graph can have large degree even though the graph spanning every global cut is a forest. Thus one cannot apply (1) on the basis of the global test alone.

## 2. Two lists of ranks

On $M$ ordered positions numbered from $0$ to $M-1$ we may propose words of $k$ cuts. A cut at $c$ puts ranks strictly below $c$ on its left. Propose words independently for each list length, before seeing which positions are used.

Suppose two lists of lengths $M,M'$ give us increasing sequences of ranks
```math
            x_0\lt \cdots \lt x_{L-1},\qquad y_0\lt \cdots \lt y_{L-1}.
```
**Matching** means finding proposed words $p,q$ in the two lists and disjoint windows of indices
```math
        a_1\lt b_1\lt a_2\lt b_2\lt \cdots\lt a_k\lt b_k
```
such that for each $i$
```math
           x_{a_i}\lt p_i\le x_{b_i},\qquad
           y_{a_i}\lt q_i\le y_{b_i}.
```
Thus observation $0$ followed by observations $`b_1,\ldots,b_k`$ lies in the same $k+1$ parts in order on both lists. Neither the ranks nor the cuts are required to agree numerically. [Fit.lean](Voronoi/RankWords/Fit.lean)

**Two-list lemma.** Assume $M,M'\le T_s$. Define
```math
     K_0=1,\qquad K_{j+1}=(j+3)(K_j+2),\qquad L=K_k^{2s+1}.
```
There is a rule proposing at most $CM$ words on a list of length $M$, with
```math
                     C=2\cdot 3^k\big((2k+10)^{2k}+s\big),
```
which always gives a match. [Rule.lean](Voronoi/RankWords/Rule.lean) · [Descent.lean](Voronoi/RankWords/Descent.lean)

This is related to stabbing interval chains by tuples. In [Alon, Kaplan, Nivasch, Sharir and Smorodinsky, Recurrence 3.6](https://web.math.princeton.edu/~nalon/PDFS/knss10.pdf#page=13), one list is divided into small blocks with separators. A tuple can use the separators or use a shorter tuple in one block with one or both boundaries appended. We use a related division into blocks. The two lists have to choose corresponding windows even when their divisions disagree.

## 3. Counting from the lemma

At a label with $w$ events assign to time $t$ the rank
```math
       2\,\#\{\text{events at or before }t\}
                  + \mathbf 1_{\{t\ \mathrm{is\ not\ an\ event}\}} .
```
This is nondecreasing. On observations of each name it is strictly increasing by separation, including when the only intervening event is at the earlier observation. For $w>0$ these ranks lie in a list of length $2w+2\le4w$. A label with no events cannot be in a repeated name. [Positions.lean](Voronoi/LocalWindows/Positions.lean)

Split each name into consecutive groups of $L$ observations, with a possible shorter remainder. Apply the two-list lemma in each full group. Make a vertex for each label and proposed word on each side. Make an edge for the group using its two selected words. Choose the observations at indices $`0,b_1,\ldots,b_k`$. At a given vertex, every observation chosen in step $i$ is strictly earlier than every one in step $i+1$, since the ranks are on opposite sides of its $i$th cut. Hence the local order holds. Groups of one name are disjoint, so each observation is used by only one edge of that name. Two different groups of the same name cannot use the same vertex. All the observations in the earlier group precede even the first observation in the later group. [Cuts.lean](Voronoi/LocalWindows/Cuts.lean) · [Samples.lean](Voronoi/LocalWindows/Samples.lean) · [Copies.lean](Voronoi/LocalWindows/Copies.lean)

The total number of vertices is at most $8CW$, so the number of observations is at most
```math
                       L(P+8CDW).
```
The [bound](Voronoi/TwinPaths/Paths.lean) $K_k+2\le3(k+4)^k$ gives (1).

## 4. A path in each of two trees

Consider two increasing lists of $K_k$ integers. The first is contained in a dyadic block of $2^h$ consecutive integers and the second in a possibly different block of length $2^{h'}$. Dyadic blocks at each scale start at multiples of their length.

For a reference entry in either list take the path from that entry up to its enclosing block. At each nonsingleton block on the path take as available cuts its start, its midpoint and its end. The end is the first integer after the block. The number of available cuts in the first list is at most $3h$. [Fan.lean](Voronoi/TwinPaths/Fan.lean)

**Two paths lemma.** We can choose one reference entry per list so that the available cuts contain a match with $k$ disjoint windows.

**Proof.** The claim for zero cuts needs just one entry. Suppose we want $j+1$ cuts. Divide the indices into $j+3$ consecutive pieces of $K_j+2$ entries each. For one piece take the smallest enclosing dyadic block of its entries in each list. The midpoint separates the first and last entries of the piece.

First suppose that some index outside a piece lies outside the enclosing blocks in **both** lists. In the interior of this piece, omitting its two ends, apply the lemma for $j$ cuts. Both reference entries lie in the corresponding enclosing blocks. We can therefore use a block boundary for the extra cut.

* If the outside index is earlier, use the starts. The extra window goes from that index to the first index of the piece.
* If it is later, use the ends. The extra window goes from the last index of the piece to the outside index.

These windows are disjoint from all $j$ windows given by induction. [Pieces.lean](Voronoi/TwinPaths/Pieces.lean) · [Extend.lean](Voronoi/TwinPaths/Extend.lean)

Otherwise, in at least one list the block of the **first** piece contains the very last entry. Say this happens in the first list. Its midpoint separates two entries of the first piece. Every later piece lies in the right half of this block. In particular its own block misses the very first entry. So in the second list every later piece's block contains the very first entry.

Apply this conclusion to the **last** piece. In the second list its block has all earlier pieces in its left half. Thus in the first list every earlier piece's block contains the very last entry. We can now use as references the last entry in the first list and the first entry in the second. In every interior piece use the midpoint of its block in each list. Both are available. There are exactly $j+1$ interior pieces. [Direction.lean](Voronoi/TwinPaths/Direction.lean) · [Fixed.lean](Voronoi/TwinPaths/Fixed.lean) · [Paths.lean](Voronoi/TwinPaths/Paths.lean)

## 5. Making the paths affordable

At a given resolution, the ranks under consideration in a list must lie in a single dyadic parent of length $2^h$. Initially we may take $h=T_s$ since all ranks are less than $T_s$. Use $s$ descents, each replacing $h$ by
```math
             u=k\,\ell(h),\qquad \ell(h)=1+\lfloor\log_2 h\rfloor ,
```
with $\ell(0)=1$. At the last resolution set $u=0$. Read ranks $x$ by their child numbers $\lfloor x/2^u\rfloor$. Equal child numbers mean the entries fall in the same block of size $2^u$. If $u\ge h$ only one such number occurs in a parent and we can just pass to the next resolution.

**Proposals.** For $`2^u>M`$ skip this resolution. Otherwise use every child number from zero to $\lfloor M/2^u\rfloor$ as a reference. List all words of $k$ cuts on its path of height $h$, multiplying each cut by $2^u$ to return to the original ranks. The child numbers from a common parent really are in a common block of length $2^h$, by taking the quotient twice. We may include useless words. [Anchors.lean](Voronoi/RankWords/Anchors.lean) · [Offers.lean](Voronoi/RankWords/Offers.lean)

Each resolution except the last costs at most
```math
          (2M/2^u)(3h)^k\le2M\cdot3^k .
```
At the last resolution $h\le (2k+10)^2$ by the [rank estimate](Voronoi/Pricing/Rank.lean). Indeed with $Q=(2k+10)^2$, from $h\le Q T_{i+1}$ we get
```math
        k\ell(h)\le k(\ell(Q)+T_i+1)\le k(4k+25)T_i\le Q T_i .
```
The cost there is at most $2M\cdot3^k Q^k$. This gives the claimed linear budget.

**Why a match exists.** Keep track of the remaining descents $r,r'$ separately. It suffices to have $K_k^{r+r'+1}$ entries. Split them in order into $K_k$ equal pieces. Look at the child numbers of the **first entries** of the pieces.

* If they strictly increase on both sides, use the two paths lemma on these $K_k$ representatives. The proposed words contain the match. Each list must indeed have length at least its $2^u$ since it contains distinct child numbers. [Read.lean](Voronoi/RankWords/Read.lean)
* Otherwise two first entries have equal child numbers on one side. The entire earlier piece has this same child number there. A descent remains on that side since at the last resolution the child numbers are the ranks themselves. Keep that piece and descend on that side alone. There are exactly enough entries for induction. [Chunks.lean](Voronoi/RankWords/Chunks.lean) · [Children.lean](Voronoi/RankWords/Children.lean)

Initially $r=r'=s$. This proves the two-list lemma and the theorem.

The initial height $T_s$ is just a convenient bound. One may start at any smaller height $h$ with $2^h$ at least the two list lengths. The estimate concerns the **number of distinct words**, independently of the size of the integers used to name their cuts.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
