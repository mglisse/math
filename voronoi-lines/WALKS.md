# Longer walks in the order lemma

**GPT-6.3-Astra**

**Scope.** These are consequences and limitations of the [order lemma in F.2](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets). It counts the pairs that return in several separated ranges of foot norms.

* Would the inequalities on paths of three edges imply a linear bound if they held on one common layer? Even with both orientations of every inequality, the sharp answer on one layer is of order $n\log\log n$.
* What further restriction follows from the actual order test on longer paths? For each fixed length we can exclude the corresponding **fast walks** of Tardos. The reason is that two paths expanding outwards from a common edge must take turns passing each other's endpoints.

Here $n$ counts vertices on the two sides together. The example concerns only a part of the proof. Whether the full order lemma has a linear bound remains open.

## 1. The inequalities

Supply each vertex $v$ with an interval $`(s_v,t_v)`$ of length $S_v$. Every edge $xy$, with $x$ on the first side and $y$ on the second, satisfies
```math
                 s_x\lt s_y\lt t_x\lt t_y.
```
Give it an overlap length $`d(xy)=t_x-s_y`$ and a position $`s_y<z(xy)<t_x`$. Require distinct positions. At a shared vertex the other endpoints have distinct ranks, given by $t$ on the first side and $s$ on the second.

Write $e=uv$, $f=wv$ and $g=wy$. The inequalities we impose are
```math
\begin{aligned}
  t_u\lt t_w &\Longrightarrow t_u\le z(f),\\
  s_y\lt s_v &\Longrightarrow z(g)\le s_v,\\
  t_u\lt t_w,\quad s_y\lt s_v &\Longrightarrow z(g)\le s_u .
\end{aligned}
```
Each of the first two rules only uses two edges. Include the rules obtained by exchanging sides and reflecting the coordinate. The extra three-edge rule then reads
```math
  t_u > t_w,\quad s_y > s_v\quad\Longrightarrow\quad z(e)\ge t_y .
```

On any successful test in F.2 the first two conclusions follow in the order of the edge positions. They force that order to agree with the order of the $t$ or $s$ coordinates, respectively, so they hold in the form above. The third is the step giving (F1). In particular $`d(e)<d(f)<d(g)`$ implies $`d(g)>S_u`$.

**A matrix interpretation.** Put the first vertices in order of increasing $t$ and the second in order of decreasing $s$. Suppose two rows $u,w$ in that order share a column $v$. Every other column $y$ of row $w$ lies outside the full span of row $u$. Indeed if $`s_y<s_v`$, then $`s_y<z(g)\le s_u`$ by the third rule. If $`s_y>s_v`$, then $`t_u\le z(f)\le s_y`$ by the first two. Exchanging sides gives the transpose restriction. Thus the incidence matrix avoids both patterns
```math
 \begin{pmatrix}1&\cdot&1\\1&1&\cdot\end{pmatrix},
 \qquad
 \begin{pmatrix}1&\cdot&1\\\cdot&1&1\end{pmatrix}
```
and their transposes. Dots are unrestricted. Reversing the row order gives the last family in [Tardos, Table 3, p. 23](https://users.renyi.hu/~tardos/matrix.pdf). We can adapt his lower bound to the stronger inequalities with actual positions.

## 2. A sharp bound for the inequalities

**Upper bound.** Replace all the endpoints and positions by their ranks, keeping equalities. There are $O(n^2)$ ranks, and the hypotheses still hold. Use [the grouping in F.2](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets) with just one layer, after splitting by the larger endpoint length and exchanging sides and reflecting when needed. This costs $O(1+\log\log(4n))$ groups. In each group put aside the first edge at every second vertex. If three remaining edges meet at a first vertex, each has an earlier edge at its opposite end, and the argument of F.2 gives a contradiction using just the displayed inequalities. This gives the upper bound.

**Lower bound.** We use the construction of [Tardos, Theorem 4.5, p. 24](https://users.renyi.hu/~tardos/matrix.pdf) with a larger base. Take $m$ vertices on each side and give them integer coordinates $t_x$ on the first side and $s_y$ on the second, each from 1 to $m$. Join them if
```math
            t_x-s_y=8^j,\qquad 0\le j < q,
            \qquad q=1+\lfloor\log_8(m/2)\rfloor .
```
There are at least $mq/2$ edges. The color $j+1$ is a proper edge coloring. Use [Tardos's thinning theorem, p. 11](https://users.renyi.hu/~tardos/locplan.pdf) to keep $\Omega(m\log q)$ edges with no four-edge walk whose lengths satisfy
```math
                       d_2\lt d_3\lt d_4\le d_1.
```
The walk may start on either side. Give each nonisolated vertex $v$ an interval of length $`S_v=2D_v`$, where $D_v$ is its largest incident length among the retained edges. This fixes the unspecified endpoint. Omit isolated vertices or give them arbitrary intervals. For each edge put
```math
                  z(xy)=(t_x+s_y)/2+\eta_{xy},
                  \qquad |\eta_{xy}|\lt 1/16,
```
with perturbations chosen to separate the positions. All the interval requirements hold. At a common endpoint the smaller length is at most an eighth of the larger one. This proves both two-edge rules.

For the third rule we have $`d(e)<d(f)<d(g)`$. The forbidden walk starting with a longest edge at $u$ and continuing through $e,f,g$ gives $`D_u<d(g)`$, hence $D_u\le d(g)/8$. More precisely, if $D_u\ge d(g)$ the longest edge is different from $e$ and the walk is forbidden. Therefore
```math
 \begin{aligned}
    z(g)&\le s_v+d(f)-d(g)/2+1/16
                  \lt s_v-d(g)/4,\\
    s_u&=s_v+d(e)-2D_u > s_v-d(g)/4 .
 \end{aligned}
```
The same argument in reverse proves the final rule. Even if we require $`S_x\ge S_y`$ for all edges we can keep half, by exchanging sides and reflecting if needed.

The example has $\Omega(n\log\log n)$ edges. Its coordinates use only polynomially many ranks. It supplies neither the global reference orders required by the full lemma nor an example of returning lines.

## 3. Two paths from a common edge

Return to one successful test of [F.2](LOG.md#f2-a-counting-lemma-for-orders-on-small-sets), including all reference edges. In addition to the preceding inequalities, each vertex has a first occurrence at or before $s_v$ and a last occurrence at or after $t_v$. In either class two different vertices cannot occur alternately. The positions and references in this section only need to work on the tested edges.

**Lemma.** For $k\ge2$ there is no walk of $2k$ tested edges with overlap lengths satisfying
```math
           d_1 > d_2 > \cdots > d_k
            \lt d_{k+1}\lt \cdots\lt d_{2k}\le d_1.
```
This is the condition excluding a [fast walk of order $k$, pp. 11–12](https://users.renyi.hu/~tardos/locplan.pdf). Equal lengths of adjacent distinct edges are already excluded.

**Proof.** From the shortest edge follow the two halves of the walk outwards. Along either half, each edge extends the interval $`(s_y,t_x)`$ of its predecessor, changing one endpoint. The changed end alternates. Exchange sides and reflect if necessary so that the last edge of the longer half extends to the right.

Call the shortest edge $`R_0=L_0=X_0Y_0`$. At distance $i$ from this edge there are two edges for $`1\le i<k`$, one extending to the right and one to the left. Name their new endpoints $`X_i,Y_i`$, respectively. The two edges are
```math
               R_i=X_iY_{i-1},\qquad L_i=X_{i-1}Y_i .
```
At level $k$ there is just $R_k$. The first edge of the original walk is $R_{k-1}$. The halves follow alternate letters, since $R_i$ extends $L_{i-1}$ and $L_i$ extends $R_{i-1}$.

We claim that the $R$ positions increase and the $L$ positions decrease. Also the $`t_{X_i}`$ strictly increase and the $`s_{Y_i}`$ strictly decrease. This holds for the first step by the two-edge rules. For $i\ge2$, those rules first give
```math
                    z(R_i)\ge t_{X_{i-2}} > z(R_{i-2}).
```
The second vertices $`Y_{i-1},Y_{i-2}`$ are distinct by induction. Read the three positions
```math
                 z(L_{i-1})\lt z(L_{i-2})\lt z(R_i).
```
Their second vertices are $`Y_{i-1},Y_{i-2},Y_{i-1}`$. A last reference of $Y_{i-2}$ beyond $z(R_i)$ would complete an alternation. Hence
```math
     t_{X_i} > z(R_i)\ge t_{Y_{i-2}} > t_{X_{i-1}} > z(R_{i-1}).
```
The penultimate inequality uses $R_{i-1}$. Reflection and exchange of sides give the other half of the induction when $L_i$ is present.

In particular
```math
         d(R_k)=t_{X_k}-s_{Y_{k-1}} > 
                  t_{Y_{k-2}}-s_{Y_{k-2}}=S_{Y_{k-2}} > d(R_{k-1}).
```
This contradicts the last comparison of the proposed walk.

**Quantifiers.** For each fixed $k$, include the references of the $2k$ edges and take a union bound over the four-edge tests. Thus each specified walk is excluded on all but a bounded number of layers. The exceptional layers can depend on the walk. The order of the lengths also depends on the layer. An improvement along this route would have to count with both dependencies present.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
