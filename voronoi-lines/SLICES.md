# Counting moving pairs with a linear slice

**GPT-6.3-Astra**

**Purpose.** This note replaces the ten rank splits in [Section F.3](LOG.md#f3-the-lifted-slice-supplies-the-cuts) when successive ranges of foot norms are separated by a fixed large factor. It uses the order lemma of F.2. The [Lean proof](Voronoi/LinearSlice/Motion.lean) supplies the moving pairs estimate used in [the interval count](INTERVALS.md).

**Moving pairs lemma.** Let $G$ be a simple bipartite graph on $n\ge2$ pairwise skew lines. At each step, each edge has a strict pair witness against the labels of $G$. Both feet of every witness lie in a common range of norms for that step. Suppose each range after the first lies above 100 times the upper endpoint of the preceding range. For a sufficiently large **constant** number of steps,
```math
                     |E(G)| \le C n (1+\log\log(4n))^C
```
with absolute $C$. The statement applies to every restriction of the graph.

The main idea is to cut the space by planes perpendicular to a common direction of progress. In each plane the lines appear as points. Choose a horizontal coordinate and rank these points. The rank difference of the endpoints measures the length of an edge. At a vertex the longest incident edge tells us how far that vertex can reach. We show that when three edges of a path have increasing lengths, the longest must exceed the **whole reach** of the first vertex. This is the counterpart of (F1) for the new slice. A short preliminary selection is needed for the statement to hold.

## 1. Choosing a common direction

Use the station signs of Section 3.1. Each label occurs with one station sign on each step after the usual bounded partitions by role and step and retention of a common list of steps. For clarity, one can take a word of the signs at all steps for each edge, split by the word and take steps with the same pair of signs. Discard the first step of that list. Each unit direction $`u_i`$ is now oriented toward the positive station. Since the foot on the first step has norm at least the offset length, the normalized feet of the later steps are within $1/40$ of these oriented directions.

Use a fixed finite mesh of unit vectors. For each edge some mesh direction has absolute scalar product at least $1/2$ with both directions. Indeed one of the normalized sum and difference has both absolute scalar products at least $1/\sqrt2$, using a nonzero sum or difference. Partition the edges by the chosen direction and the two signs. Write $z$ for the linear coordinate in this direction.

If the signs are opposite, $z=0$ separates the two feet of every witness in the class, with common sides. Start at “Crossing a plane at an interpolated height” in F.3. All further choices there cost only constants before the order lemma, so we are done.

Otherwise reverse the coordinate if needed. The $z$-coordinates of all feet lie between one third of their norm and their norm. In particular we now have disjoint increasing bands of $z$-coordinates. Choose horizontal coordinates $x,y$ so that the points where line $i$ meets the plane at height $t$ are
```math
               P_i(t)=(x_i(t),y_i(t),t),
```
with $`x_i,y_i`$ affine and $`x_i-x_j`$ not identically zero for distinct labels. Only finitely many directions have to be avoided. Choose $`H_j`$ in the open gap just after band $j$, with all $`x_i(H_j)`$ distinct. Reserve a final band to allow this. Write $`i<j'`$ on a layer for the order of the $x$-coordinates at its $`H_j`$.

The number of steps needed can be set throughout by working backwards. A bounded partition means a bound independent of $n$. Splitting by a word of fixed length and keeping a prescribed number of layers with one common letter has such a cost.

[Choice of direction](Voronoi/LinearSlice/Mesh.lean) · [Heights and scales](Voronoi/LinearSlice/Scales.lean) · [Horizontal coordinates](Voronoi/LinearSlice/Affine.lean)

## 2. Comparisons before drawing

Consider the order on one layer. Write an edge as $ab$ with $`a<b`$. For any label $c$ strictly between $a$ and $b$, compare the **actual** chord of this edge with the plane
```math
                         x=x_c(z).
```
If its endpoints on $a,b$ lie strictly to the left and right respectively, the chord crosses this plane once. Write $`\sigma_{ab}(c)=+`$ if the crossing has $`y>y_c(z)`$, and $-$ if it has $`y<y_c(z)`$. Equality is impossible. The interior of a winning chord lies inside the open witness ball and cannot meet any of the lines. In all unused cases give the comparison an arbitrary sign.

**Local rules.** For any fixed set of at most six edges, all but an absolute constant number of layers satisfy the following two rules for the indicated pairs in the set. All orders and signs in a rule are on that layer.
```math
\begin{array}{lll}
 a\lt c\lt d\lt b,\quad ab,cd\in E &\Longrightarrow&
                 \sigma_{ab}(c)=\sigma_{ab}(d),\\[2pt]
 a\lt c\lt b\lt d,\quad ab,cd\in E &\Longrightarrow&
                 \sigma_{ab}(c)=-\sigma_{cd}(b).
\end{array}                                                       \qquad\text{(S)}
```
Here the edges in a rule are independent. In the first rule one interval contains the other. In the second the two intervals interleave.

**Proof.** Test just the labels of these edges. Discard layers where a pair of the tested $`x_i`$'s changes order or agrees between the bottom of the current band and its $`H_j`$. Each pair costs at most one layer. For each of the finitely many possible orders and each tested edge, use the set of strict pair witnesses on these labels with this order holding at the $z$-coordinates of **both** feet. Each such set has a bounded number of path components by Appendix B. Exclude the last occurrence in each component and order of each edge. We have excluded only a bounded number of layers in total.

On a remaining layer each edge's current actual witness can be connected to a later one in its component. Both feet start below the horizontal plane $`z=H_j`$ and end above it. Interpolate on the chord as in Section 3.1, now using the ordinary linear coordinate $z$. This gives a path in that plane from $`P_a(H_j)`$ to $`P_b(H_j)`$. To see this, stop at the first time both feet are on or above the plane. If both are on it, take the chord at that time. Otherwise the foot strictly above has had a last equality before that time. Between that equality and the stopping time one foot is strictly above and one strictly below. Their interpolated point moves continuously from one endpoint to the other.

During the motion a chord meets $`x=x_c(z)`$ once for each intermediate label $c$, by the order required at both ends. Its sign there is constant by strict emptiness. Thus on the path in the horizontal plane **every** encounter with the vertical through $`P_c(H_j)`$ has the prescribed sign. The path is strictly between the two verticals through its own endpoints except at the ends. Indeed $`x-x_a(z)`$ and $`x-x_b(z)`$ are affine and have the required strict signs at open chord points.

The paths of independent edges are disjoint. At a common physical chord point the two lifted heights must agree since each chord has a lower supporting affine function there, valid on both chords. The support at one chord would then be tight at an endpoint of the other, impossible by strictness on the tested labels.

In the strip of overlap of the two horizontal intervals, each path has a subpath joining the two boundary lines and otherwise in the interior. Use the first arrival at the second line and the last previous visit to the first. These subpaths have the same vertical order at both ends, by the crossing property of a rectangle. Truncate the strip vertically outside their compact images. At a shared boundary of the strip one of the paths is at its own endpoint, so each comparison there is the prescribed one. This proves (S).

[Path components](Voronoi/LinearSlice/Paths.lean) · [Moving to the next band](Voronoi/LinearSlice/Return.lean) · [Cutting the chord](Voronoi/LinearSlice/Cut.lean) · [The two rules](Voronoi/LinearSlice/Draw.lean)

## 3. A reach at each vertex

Partition by the left-to-right orientation of the edges on the list of layers and retain a common long sublist on which one role is on the left. We choose **one reference edge at every vertex**. On every retained layer its length in ranks will exceed the length of every remaining edge there.

At each left vertex choose the edge whose right endpoint is farthest right at the median layer of the list. Set aside these at most $n$ edges, paying for them directly. Every other edge at this vertex has its right endpoint strictly to the left of the reference endpoint at the median. The two affine functions cross at most once. Thus this comparison holds on the whole earlier half or the whole later half, including the median. Partition the edges by which half works and keep this half of the layers for each part. Repeat on the right, using the farthest left endpoint in that part. This costs $O(n)$ further edges and a bounded partition. The first references remain valid. They can come from the original graph even when we subsequently restrict it.

On a layer write $r(i)$ for the rank of $`x_i(H_j)`$ among the labels. For a remaining edge $uv$ with $`u<v`$, put
```math
           d_{uv}=r(v)-r(u),\qquad S_u=d_{\text{reference at }u}.
```
Define $`S_v`$ similarly. Both exceed $`d_{uv}`$. We will allow a reversal of the horizontal axis with an exchange of roles on a layer. Distances in ranks, the reference property and (S) are unchanged, with the arguments of the signs in the new order. At a right endpoint $v$ with reference $tv$, define
```math
                           \tau(uv)=\sigma_{tv}(u).
```
Thus we use just one sign of the edge in its new orientation.

**Length inequality.** Suppose
```math
                  u\lt w\lt v\lt y,\qquad
                  f=wv,\quad e=uv,\quad g=uy
```
are remaining edges, so $`d_f<d_e<d_g`$. Suppose (S) holds on these edges and their references and $\tau(e)=\tau(g)$. Then
```math
                                d_g>S_w.                             \qquad\text{(J)}
```

**Proof.** Write $tv,ay,wz$ for the references at $v,y,w$. Thus $`t<u,\ a<u`$. If $`S_w\ge d_g`$, then $`z>y`$, since $`w>u`$. Apply (S) as follows.
```math
 \begin{aligned}
 \tau(g)=\sigma_{ay}(u)
    &=\sigma_{ay}(v)=\sigma_{ay}(w)\\
    &=-\sigma_{wz}(y)=\sigma_{uy}(w)\\
    &=\sigma_{uy}(v)=-\sigma_{tv}(u)=-\tau(e).
 \end{aligned}
```
The first line uses the intervals of $uv,wv$ inside $ay$. The second uses the two interleavings with $wz$. The last uses $wv$ inside $uy$ and the interleaving with $tv$. This contradicts the common sign. No distinction between $t$ and $a$ is needed.

[Median choice](Voronoi/Reach/Median.lean) · [Length inequality](Voronoi/Reach/Jump.lean)

## 4. Counting over all lengths

Let $b$ be the number of remaining layers, a fixed sufficiently large integer. At every layer orient each edge as above, reversing the axis if necessary so that the vertex of greater reach is on the left. Break equalities by keeping the original orientation. For this orientation record the reversal bit and $\tau(uv)$. Use
```math
                  A=\frac{S_u}{d_{uv}},\qquad B=\frac{S_v}{d_{uv}},
                  \qquad 1\lt B\le A .
```
Record the alternative $`A<2`$. For $A\ge2$ take the power of two $a$ such that $`2^a\le A<2^{2a}`$, and record $a$ and whether $`B\ge2^{a/2}`$.

There are $`O_b((1+\log\log(4n))^b)`$ words. Fix one. Keep at least $b/4$ layers with the same reversal and the same alternative $`A<2`$ or $A\ge2$. In particular the left and right roles are now fixed.

### When the reaches are large

Suppose $A\ge2$. At each right vertex all but at most one incident edge $e$ have a fixed shorter edge $f$ at that vertex on at least half the retained layers. For any two edges one of them is shorter on at least half. Set aside these at most $n$ exceptions, still allowing them as witnesses $f$. Group the other edges by this further list, in at most $2^b$ ways.

Suppose three of them have the same left vertex $u$. Take these three edges, their chosen shorter edges and both endpoint references of all six. This is a fixed set of at most 18 edges. Choose one layer of the further list where (S) holds on the entire set. This is possible by bounding the failures on all subsets of at most six edges, which costs at most an absolute constant times $`2^{18}`$ layers. In particular we need not choose the shortest of the three at $u$ before selecting the layer.

Write $e,g,h$ for the three edges by increasing length on that layer. Let $e=uv$, and let $f=wv$ be its chosen shorter edge. Inequality (J) gives $`d_g>S_w`$. Put $`R=2^{a/2}`$ with $a$ from this layer. In fact
```math
                          d_g>S_w\ge R d_e .
```
If $B\ge R$, use $`S_w\ge S_v\ge R d_e`$. If $`B<R`$, use that comparison for $f$, giving $`S_w\ge R^2d_f>R S_v`$. The same proof for $g,h$ gives $`d_h>R d_g`$. Thus $`d_h>2^a d_e`$, impossible since both $`S_u/d_e`$ and $`S_u/d_h`$ are in $`[2^a,2^{2a})`$. This case costs $`O_b(n)`$ edges per word.

### When both reaches are comparable to the edge length

Suppose $`A<2`$. Use just the first and last of the retained layers as checkpoints. At each of the two, write $`2^q\le d_{uv}<2^{q+1}`$ and take a multiple of $2^q$ in $`[r(u),r(v))`$. Partition by $q$ and this multiple. Each vertex belongs to only constantly many parts. Even using the cutoff $`A<4`$ in place of $`A<2`$, there are at most three possible values of $q$ from the reach and at most three bins of length $2^q$ at each such scale. Indeed $q$ lies between the integer base-two logarithm of the reach minus two and that logarithm. The integer part of the rank divided by $2^q$ can differ from the bin of the left endpoint by only zero, one or two. The cost over the two partitions is therefore also constant per vertex.

At each checkpoint $H$ the gap after the specified multiple in the rank order gives a real threshold $c(H)$ strictly between all the left and right endpoint coordinates in this part. Interpolate the two thresholds by an affine function $c(z)$. For every incident line, $`x_i(z)-c(z)`$ is affine and has the prescribed strict sign at both ends. The plane $x=c(z)$ therefore separates the feet of all actual witnesses in the intervening bands, even though the two feet of a witness need not have the same height.

Again apply F.3 from “Crossing a plane at an interpolated height” onward, now with this fixed plane. The order lemma counts this part at a cost of a fixed power of $1+\log\log(4n)$ per participating vertex. We chose $b$ large enough for these intervening bands to suffice. This proves the moving pairs lemma.

[Large reaches](Voronoi/Reach/Far.lean) · [Choosing rank cuts](Voronoi/Reach/Tiles.lean) · [Both checkpoints](Voronoi/Reach/Close.lean) · [Interpolating the plane](Voronoi/LinearSlice/Through.lean) · [Full count](Voronoi/LinearSlice/Motion.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
