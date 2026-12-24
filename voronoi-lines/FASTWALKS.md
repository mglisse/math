# Shorter tests for fast walks

**GPT-6.3-Astra**

**Theorem.** Color the edges of a simple bipartite graph on $n$ vertices properly with integers from $0$ to $M$. Write $s=\log^* M$, the least number of binary logarithms needed to reach at most one. If there is no fast walk through order $11s+2$, there are at most $n\cdot 2^{916(s+1)}$ edges. We also give the version for many colorings with exceptions, used in the nearest-line problem.

**Idea.** A logarithm of the color range used to cost half the remaining walk length. Here it costs **eleven steps**. The point is to recover an edge coloring after each logarithm. The earlier argument gave numbers at vertices with good local comparisons. The new argument shows that these numbers also compare correctly at the remote ends of two paths.

## 1. Two increasing arms

A [fast walk](https://users.renyi.hu/~tardos/locplan.pdf#page=11) of order $k$ has $2k$ edges whose successive colors satisfy
```math
           c_1>c_2>\cdots>c_k\lt c_{k+1}\lt \cdots\lt c_{2k}\le c_1.
```
Vertices or edges may repeat. Start instead at the edge $`x_0 y_0`$ of color $c_k$. Walk out through its endpoints along
```math
                 x_0,x_1,\ldots,x_t
       \qquad\text{and}\qquad
                 y_0,y_1,\ldots,y_{t+1}.
```
These are **arms** of lengths $t$ and $t+1$, with the starting edge in common. Each arm has strictly increasing colors starting from the common edge. For $t=0$ the last edge of the first arm is the common edge. Absence of the fast walk of order $t+1$ means that the last edge of the second arm has strictly larger color. We refer to this as the **arm comparison**.

The vertices $`x_t,y_{t+1}`$ are on the same side of the graph. We seek an integer label $a(v)$ at each vertex such that
```math
                            a(x_t)\lt a(y_{t+1}).                \qquad\text{(1)}
```
Then color an edge by the **sum of its two labels**. For $t=0$ the other endpoint is unchanged, so (1) preserves the order of incident edges. For $t>0$ remove the last step of both arms. Equation (1) now compares $x_{t-1}$ with $y_t$ as well. Adding gives the desired arm comparison. Thus it suffices to prove (1) on the original increasing arms. [Ends.lean](Voronoi/Dash/Ends.lean) · [Preserve.lean](Voronoi/Dash/Preserve.lean)

We use the same local selections as in [the earlier proof](ITERATES.md#3-increasing-sequences-at-vertices). Section 2 states precisely what we take from it. Sections 3 and 4 prove (1). Section 5 accounts for every selection and gives a uniform result for several layers.

## 2. Nine reserved edges at a vertex

**Local input.** Reserve a path of nine edges from each vertex of positive degree. Start above every retained incident edge and increase at every step. Write $`p_0(v),\ldots,p_8(v)`$ for the colors along this path. These numbers belong to the vertex. In particular every incident edge uses the same path there.

When the original arm comparisons hold on the edges under consideration and their reserved paths, we have
```math
\begin{aligned}
 p_i(x_t)&\lt p_i(y_{t+1}),\\
 p_{i+1}(x_t)&\lt p_i(y_{t+2}).
\end{aligned}                                                    \qquad\text{(2)}
```
For the second comparison continue the longer arm one more step. In each line simply follow the reserved paths from the indicated endpoints, far enough to read the displayed entries. The extended arms still differ by one in length. These are the distant versions of the comparisons on paths of two and three edges in [Section 3 of ITERATES.md](ITERATES.md#3-increasing-sequences-at-vertices). [Tracks.lean](Voronoi/Chase/Tracks.lean)

**Which half to keep.** For an edge $uv$ put $`w_i(uv)=|p_i(u)-p_i(v)|`$. After grouping by the [fixed pattern of comparisons](Voronoi/Compression/Stamp.lean) and paying for groups of low density, the widths have no internal peak. So either the last four steps have nondecreasing widths, or the first four have nonincreasing widths. Use indices $0,\ldots,4$ again, replacing the records by
```math
   p_i^{+}(v)=p_{4+i}(v)
         \qquad\text{or}\qquad
   p_i^{-}(v)=M-p_{4-i}(v),
```
respectively. Call the two cases **forward** and **backward**. From now on $p,w$ refer to the chosen records and widths. The $p_i$ are strictly increasing in $i$ in both cases. In the backward case the incident orders in the local lemma are reversed. We keep the original orders when walking along the arms.

Here are the consequences of the [local compression lemma, Section 4](ITERATES.md#4-reducing-the-range-of-the-integers), with the indexing used in Lean.

* At each index the same side has the smaller entry on all edges. The sides alternate. For each side let $j$ be the index among $1,2$ where this side has the smaller entry.
* Put $`B_j(v)=p_{j+1}(v)-p_j(v)`$ on that side. For every edge $uv$ there with $v$ on the chosen side,
```math
            64w_j(uv)\lt w_{j+1}(uv)\lt B_j(v)\lt 3w_{j+1}(uv).  \qquad\text{(3)}
```
* At any vertex on the other side, list its neighbors in the **original** increasing order of incident colors. On this list $`\lfloor\log_2 B_j(v)\rfloor`$ strictly increases in the forward case and strictly decreases in the backward case. One extra reference at the vertex being compared suffices for this last assertion. We keep both an earlier and a later reference so either case is available.

The first two facts use the two stars of 66 edges in the earlier proof. The last uses a turn through the extra reference, as in [Comparisons.lean](Voronoi/Compression/Comparisons.lean). See also [Valley.lean](Voronoi/Compression/Valley.lean), [Spans.lean](Voronoi/Compression/Spans.lean) and [Span.lean](Voronoi/Sprint/Span.lean).

## 3. Forward records

Use $`a(v)=\lfloor\log_2 B_j(v)\rfloor`$, with $j$ chosen for the side of $v$. The local input gives (1) for $t=0$. Let $t\ge1$ and take $j$ for the side of $`x_t,y_{t+1}`$. These two vertices have the **smaller** entry at $j$ and the **larger** at $j+1$.

Extend the longer arm to $y_{t+2}$. The second comparison in (2) gives the upper end of the following interval. For the lower end use the first comparison on shorter arms with their roles interchanged. Set $`y_{-1}=x_0`$ when $t=1$, in which case $`y_{t-2}=x_{t-1}`$.
```math
  p_j(y_{t-2})\le p_j(x_{t-1})\lt p_{j+1}(x_{t-1})
       \lt p_{j+1}(x_t)\lt p_j(y_{t+2}).
```
In particular
```math
\begin{aligned}
 w_{j+1}(x_{t-1}x_t)
    &\lt p_j(y_{t+2})-p_j(y_{t-2})\\
    &\le w_j(y_{t-1}y_t)+w_j(y_{t+1}y_{t+2}).
\end{aligned}                  \qquad\text{(4)}
```
For the last inequality, along the four steps from $y_{t-2}$ to $y_{t+2}$ the values at index $j$ go down, up, down, up. Count just the two rises.

Both rises are less than $`B_j(y_{t+1})/64`$. For the second this is (3). For the first use also $`B_j(y_{t-1}) < B_j(y_{t+1})`$, by the local comparison at $y_t$. With (3) at $x_t$ we conclude
```math
                         B_j(x_t)\lt \frac6{64}B_j(y_{t+1}).
```
Thus the strict comparison survives rounding the logarithms. [Forward.lean](Voronoi/Sprint/Forward.lean) · [Gaps.lean](Voronoi/Sprint/Gaps.lean)

## 4. Backward records

Now use $`a(v)=\lfloor\log_2 M\rfloor-\lfloor\log_2 B_j(v)\rfloor`$. Again (1) holds for $t=0$ by the local comparison. To prove it for $t\ge1$ we want the opposite inequality between the lengths. The point of the extra steps below is to put the two small gaps **on the shorter arm**.

Extend the shorter arm by three steps to $x_{t+3}$ and the longer by one to $y_{t+2}$. In the reversed records (2) becomes
```math
          p_i(y_{t+1})\lt p_i(x_t),
        \qquad
          p_{i+1}(y_{t+2})\lt p_i(x_t).
```
Indeed subtraction from $M$ reverses the comparisons, and reversing the indices exchanges which side uses the larger index in the second comparison. Use this second comparison with $t-1$ and use the first with the roles interchanged at length $t+2$. This gives
```math
  p_j(x_{t+3})\lt p_{j+1}(x_{t+3})\lt p_{j+1}(y_{t+2})
       \lt p_{j+1}(y_{t+1})\lt p_j(x_{t-1}).
```
This time count just the two drops in the four steps from $x_{t-1}$ to $x_{t+3}$ at index $j$.
```math
\begin{aligned}
 w_{j+1}(y_{t+1}y_{t+2})
   &\lt p_j(x_{t-1})-p_j(x_{t+3})\\
   &\le w_j(x_{t-1}x_t)+w_j(x_{t+1}x_{t+2}).
\end{aligned}
```
By the local comparison at $x_{t+1}$ we have $`B_j(x_{t+2}) < B_j(x_t)`$. Thus $`B_j(y_{t+1})\lt (6/64)B_j(x_t)`$, as required. [Restrict.lean](Voronoi/Chase/Restrict.lean) · [Reverse.lean](Voronoi/Sprint/Reverse.lean) · [Decrease.lean](Voronoi/Dash/Decrease.lean)

**Length check.** To handle all shorter-arm lengths up to $l$, the largest shorter-arm length in (2) is $l+2$. Reading a record adds at most nine edges there. Hence the original comparisons through shorter-arm length $l+11$ suffice. With these labels the new color is at most $2\lfloor\log_2 M\rfloor$. For $M=0$ the existence of even one reserved increasing path is already impossible on a successful layer. Lean reuses [the filled records](Voronoi/Compression/Fill.lean), which double the labels and add a fixed offset per side before summing. The resulting bound is $4\lfloor\log_2 M\rfloor+50$. [Clear.lean](Voronoi/Dash/Clear.lean) · [Range.lean](Voronoi/Dash/Range.lean)

## 5. Counting with several layers

**Uniform theorem.** Write $T_0=1$, $`T_{r+1}=2^{T_r}`$ and take $M\le T_r$. Give the graph $b$ colorings by integers in $[0,M]$. We call these layers. Assume
```math
 b>1296k\left(2^{152}\cdot 1296^{13}\right)^r.
```
For each set of at most $1188(6\cdot3^{12})^r$ edges, on all but at most $k$ layers the coloring on this set is proper and the arm comparisons hold through shorter-arm length $11r+1$. The exceptional layers may depend on the set. Then
```math
                |E|\le 2^{(r+1)(105b+811)} n.
```
Here $n$ counts vertices on the two sides together. Taking $b=1,k=0,r=\log^* M$ proves the opening theorem. [Uniform.lean](Voronoi/Wages/Uniform.lean) · [Statement.lean](Voronoi/Wages/Statement.lean)

**Proof.** We count edges per incident vertex using the [reference selection rule](ITERATES.md#2-a-colored-graph-problem). In one round we obtain both earlier and later edges at both endpoints. The retained set of layers has at least $1/1296$ of the previous size. The references come from the graph just before selection. If every possible retained graph has at most $A$ edges per incident vertex, the old graph has at most $`e_b(e_b(A))`$, where
```math
                e_b(A)=16u+u^2 2^b A,\qquad u=16\cdot 2^b.
```
This is [the selection at one end](Voronoi/Overlap/Batches.lean) applied [at both ends](Voronoi/Compression/Larger.lean). Fix local orders by breaking ties at the start. Only comparisons on a successfully tested set will need strict inequalities between colors.

Perform the following operations for one logarithm.

1. Use nine rounds to prepare increasing paths at the vertices. Start with the last selected reference and at each new vertex use a reference from one round earlier. The paths are fixed before any test.
2. Partition by the pattern on an edge, choosing one pattern and a common subset of layers on each part. There are $2^{152}$ possible patterns, recording eight bits at each of the nine original entries and the two lists of five entries. At each entry record for both roles the four comparisons in [Stamp.lean](Voronoi/Compression/Stamp.lean). These concern which side is larger, whether widths increase, whether they grow by a factor above 64 and whether one interval is at most half the other. Choose a most frequent pattern at each edge, and partition by this pattern and the subset where it occurs. This costs a factor at most $2^{152+b}$ in density and $2^{152}$ in layers.
3. Use one round for the earlier and later references in the local lemma. If the remaining density is at most 65 we can pay for this part. Otherwise each side has a vertex with at least 66 incident edges. Use the stars and their references to deduce the common local properties of Section 2. They are consequences of the pattern. One successful layer on each prescribed test suffices to prove them. [Fans.lean](Voronoi/Compression/Fans.lean)
4. Use three rounds for the extra steps of Sections 3 and 4. We now have a new coloring in every retained layer, defined by the common choice of half and the sum of endpoint labels.

Given any test on the new graph, enlarge it in reverse order. Adding the later references at both ends multiplies the test size by at most three per round. In step 3 also add earlier references, for a factor at most six altogether. Thus a test of $N\ge1188$ edges becomes one on at most $6\cdot3^{12}N$ old edges, which also allows for the separate star tests. On every successful layer of the enlarged test, the comparisons proved in Sections 2–4 apply to all the walks on the original test. In particular **the number of exceptions stays at most $k$**. [Enlarge.lean](Voronoi/Pace/Enlarge.lean) · [Both.lean](Voronoi/Pace/Both.lean) · [First.lean](Voronoi/Pace/First.lean)

There are thirteen rounds per logarithm. At the end allow one final round for the base case. This gives exactly the layer requirement in the theorem. The base case needs only one reserved edge per vertex. For each vertex $u$, assign to each incident edge $uv$ the word of colors of the reserved edge at $v$ on the retained layers. No two incident edges can have the same word, by the first comparison of (2) at $t=i=0$ on one successful layer. One also has enough layers for the star tests at every earlier step since each remaining selection can only decrease the number of layers. Thus the remaining density is at most $(M'+1)^b$ for final range $M'$. [Degree.lean](Voronoi/Compression/Degree.lean) · [Count.lean](Voronoi/Pace/Count.lean)

For the numerical estimate, if the input range is at most $128T_{i+1}$, the new range is at most $`4(T_i+7)+50\le128T_i`$. Hence $M'\le128$. Write $\ell$ for binary length, taking $\ell(0)=1$. By direct substitution, $\ell(e_b(A))\le\ell(A)+4b+25$. The base case including its round costs at most $17b+51$ bits. Each logarithm adds at most
```math
                 13(8b+50)+(b+154)+7=105b+811
```
bits, allowing for the pattern factor and the 65 edges per vertex. This proves the bound. [Round.lean](Voronoi/Wages/Round.lean) · [Charge.lean](Voronoi/Wages/Charge.lean)

**Scope.** The two applications to moving pairs have tests on pairs of edges or subsets of at most four edges. Even after including references these cause only polynomially many exceptions in the test size, by a union bound. Thus an exponential number of observations in $r$ suffices for the graph argument. [LOGSTAR.md](LOGSTAR.md) accounts for the number of intervals needed to supply those observations and the subsequent count of repetitions.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
