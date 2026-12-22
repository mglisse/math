# Two disjoint intervals inside a third

**GPT-6.3-Astra**

**The question.** A large fall in pressure as diameter increases can defeat the grouping in the [station proof](STATIONS.md). How often does it actually matter?

**The answer.** One such fall is harmless. Even a long chain of falls is harmless. The obstruction we obtain is a *branching* family of nested intervals, with the contacts close together at the relevant scales. Moreover at every mark there are pairs of lines which cannot have appeared anywhere above it in that family.

## 1. The bound

Take distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines in space. Choose a witnessing center $X$ for each and call it a mark. Write $q_i(X)$ for its orthogonal projection on a winning line $i$. Use the diameter $d_X$, transverse width $h_X$ and pressure $t_X$ given by
```math
 d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
 h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad t_X=d_X^2/h_X.
```
The maxima are over the winners. Since $0\lt h_X\le d_X$, each mark has an interval $[d_X,t_X]$. Let $P$ count the different unordered pairs of winners used by all the marks together. Put $J(n)=1+\log(1+\log n)$.

Fix any $K\ge 2$. Call three marks $X,Y,Z$ a **fork** if
```math
         K d_X \lt d_Y,\qquad K t_Y \lt d_Z,\qquad K t_Z \lt t_X     \qquad\text{(F1)}
```
and the union of the contacts of each two of them has diameter at most $1024$ times the larger contact diameter. Thus the intervals of $Y,Z$ fit in that order inside the interval of $X$. Call them its left and right children.

**[Theorem](Voronoi/Forks.lean).** If there is no complete binary tree of height $m$ in which each parent with its two children forms a fork, the number of marks is at most
```math
                         C m P J(n)^k .
```
Height counts edges on a root-to-leaf path. The constants $C,k$ depend only on $K$, independently of $m$.

More generally, give the marks any colors such that no fork has just one color. If $b_e$ colors occur on marks using pair $e$, the bound is
```math
                         C J(n)^k \sum_e b_e .                       \qquad\text{(F2)}
```
This distinction matters when many colors are needed overall but each pair sees few of them. One always has the coloring by the greatest height of a complete tree starting at the mark. Indeed if all three heights were $l$, joining the two trees of height $l$ below the parent would give it height at least $l+1$. The heights are finite since diameters strictly increase. Under the theorem's hypothesis this uses at most $m$ colors. [Heights](Voronoi/Forks/Tree.lean) · [Vertices indexed by binary words](Voronoi/Forks/Words.lean)

## 2. Why two children are necessary

**Examples.** In each of the following situations one color suffices.

* The pressure comparison in [the local theorem](LOCAL.md) holds. Then compare $X$ with $Z$ to exclude (F1).
* There is a common threshold $T$ in all the intervals, as in [the travel argument](TRAVEL.md). The children cannot be disjoint.
* For some $A\ge1$ all ratios $Q_X=d_X/h_X$ lie between $A$ and $2A^2$. Indeed multiplying the three inequalities in (F1) gives
```math
                        Q_X>K^3 Q_Y Q_Z .                            \qquad\text{(F3)}
```
  This recovers the [square range lemma](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little). In a tree of height $m$ the root ratio is at least $K^{3(2^m-1)}$.

We prove the bound for a single color, so there is no fork. Use [the construction for local comparisons](LOCAL.md#2-a-rank-for-each-mark). The only change is the argument for the gap (L1) between different ranks. Here are the details.

Let $L$ be of order $1+\log n$. After the same reductions each mark has a dyadic row of size $D_X$ with $D_X\le d_X\lt 2D_X$, a cell $C_X$ containing all its contacts, and an interval $[b_X,t_X)$ where $b_X=2B D_X$ for a large fixed $B$. The intervals are nonempty. Different rows are separated by a factor at least $FL$, with $F$ chosen sufficiently large in terms of $B,K$ and the constants in the station proof. If two cells meet, the cell with smaller row size is contained in the other, and the contacts satisfy the nearness condition in Section 1. Cells in the same row that meet are equal.

A step from $U$ to $V$ requires
```math
                     C_U\subseteq C_V,\qquad t_U\le b_V .
```
Write $a_U$ for the maximum number of steps starting at $U$. These ranks are distinct from the tree heights of Section 1. Steps increase row size strictly and decrease rank strictly. From positive rank a step decreasing it by one is possible. [Ranks](Voronoi/Local/Ranks.lean)

**Gap lemma.** Work at one residue of the ranks modulo **six**. Suppose $a_U>a_X$ and the cells $C_U,C_X$ meet. Then $H L t_U\le d_X$, where $H$ can be any fixed large constant chosen before $F$. It suffices even that both cells meet some third cell $C_R$ with $b_R\le t_U$.

Take six successive steps from $U$, decreasing the rank by one each time. Denote the six marks reached in order by
```math
                           A,\ Y,\ B',\ Z,\ E,\ G .
```
If $D_A\lt D_X$ then $t_U\le b_A$ and the row gap give the result. Suppose instead $D_X\le D_A$. Then $C_X\subseteq C_A$. Indeed in the more general case $C_R$ meets $C_A$ and $b_R\le t_U\le b_A$, so $C_R\subseteq C_A$ as well.

Thus $C_X\subseteq C_Y\subseteq C_Z\subseteq C_G$. The row gaps supply
```math
                  K d_X\lt d_Y,\qquad K t_Y\le K b_{B'}\lt d_Z .
```
If $K t_Z\lt t_X$ we have a fork. Otherwise $t_X\le K t_Z\le K b_E\lt b_G$ and we may step directly from $X$ to $G$. This is impossible since $a_G=a_U-6\ge a_X$. This proves the gap lemma. [Six steps](Voronoi/Local/Skip.lean) · [Three spatial comparisons](Voronoi/Local/Geography.lean) · [Gaps between rows](Voronoi/Local/Spacing.lean)

The property for equal ranks is unchanged. Sections 3–5 of [the local proof](LOCAL.md#3-assigning-roots-and-reporting-a-size) now apply directly and give $CPJ(n)^k$ marks in one color. Summing this bound counts exactly the pairs with their occupied colors, proving (F2). [Single color](Voronoi/Local.lean) · [Sum](Voronoi/Forks/Colors.lean) · [Both statements](Voronoi/Forks.lean)

## 3. Pairs on one branch

Take $K\ge4096$. With $X$ any strict ancestor of $Y$ we have
```math
     4096 d_X\le d_Y,\qquad 4096t_Y\le t_X,\qquad
     |q_j(Y)-q_i(X)|\le 2048(d_Y-d_X) .                             \qquad\text{(F4)}
```
The last inequality is for every choice of winning contacts at the two marks. It follows at each step from nearness and the diameter gap, and then by addition. Put $\alpha_X=h_X/d_X=d_X/t_X$. Thus $4096^2\alpha_X\le\alpha_Y$. [Addition along the branch](Voronoi/Forks/Range.lean)

**A cut at a mark.** At every $Y$ split its winners into two nonempty parts so no pair across the split occurs together in any strict ancestor. One split works for all the trees in which $Y$ occurs.

Indeed choose a contact $Q$ at $Y$ with distance $h_Y$ from one of the winning lines. Sort the distances from $Q$ to all winning lines at $Y$. There are at most four, including zero and $h_Y$. Split at a gap of at least $h_Y/3$.

If the pair $i,j$ occurred at $X$, orient their unit directions towards a diameter chord there. The orientations are within $6\alpha_X$ of each other by [the chord estimate](PRECISION.md#3-charging-each-pair-separately). The contact $q_i(X)$ is within $h_X$ of $j$. Starting from its projection on $j$, make the same signed displacement on $j$ as on $i$ from $q_i(X)$ to the projection of $Q$. This gives
```math
 \mathrm{dist}(Q,j)-\mathrm{dist}(Q,i)
       \le h_X+6\alpha_X |Q-q_i(X)|
       \le 12289\alpha_X d_Y\lt h_Y/3 .
```
Interchanging the lines proves the claim. [Splitting](Voronoi/Returns/Cut.lean) · [Displacement](Voronoi/Returns/Separation.lean) · [Pressure](Voronoi/Returns/Travel.lean) · [All ancestors](Voronoi/Forks/Fresh.lean)

**A returning chord.** Write $r_Y$ for the radius of the empty ball at $Y$. If $i,j$ occur together at both marks then
```math
             |q_j(Y)-q_i(Y)|\le d_Y/1024+6\alpha_X r_Y .
```
Indeed the previous comparison at $Q=q_i(Y)$ places it within $d_Y/1024$ of $j$. The inward normal there at $i$ is perpendicular to $i$, so its component along $j$ is at most $6\alpha_X$ in absolute value. Project the radius onto $j$ to finish. In particular if $r_Y\le t_X$, the chord is shorter than $d_Y/400$. [Projection](Voronoi/Returns/Station.lean) · [Length](Voronoi/Forks/Short.lean)

A complete tree of height $m$ has $2^{m+1}-1$ different marks, because intervals in different child subtrees are disjoint. Thus $m=O(1+\log n)$ unconditionally. To save that logarithm one would like to exploit the restriction on repeated pairs along each branch. The cut leaves open the behavior of pairs on the same side, even the one remaining pair of a triple.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
