# Nearly parallel lines at a common angular scale

**GPT-6.3-Astra**

**Question.** Suppose all the lines make very small angles with each other. Can we remove a logarithm in the [general estimate](ANCHORS.md) with a constant that stays bounded as these angles go to zero? The [transverse estimate](GUARDS.md) has a constant that depends on a lower bound for an angle. Here we give a different argument. It uses two measurements of the same chord. The second stretches directions perpendicular to a line in inverse proportion to the angular spread.

For pairwise skew lines, count the distinct triples and quartets attained as exact sets of nearest lines. We prove a bound of
```math
                        C P(1+\log(1+\log n))^k
```
when the angles at each mark are comparable to one another and the chords joining the contacts are comparable in both measurements. Here $P$ counts the different pairs used. There is no common scale for the angles, the chords or the empty spheres. The constants depend only on the comparison ratios. [Lean theorem](Voronoi/Bundles.lean)

## 1. Statement

Take $n\ge1$ pairwise skew lines in three dimensions. Take a family of different triples and quartets, each the exact set of nearest lines to a point $X$ of our choice. Call these chosen centers marks. The contacts $`q_i`$ at a mark are its orthogonal projections on the nearest lines. Use unit directions $`u_i`$ for the lines, with either choice of sign, and put
```math
  s_{ij}=\min(|u_i-u_j|,|u_i+u_j|),\qquad
  d_{ij}=|q_i-q_j| .
```
Thus $`s_{ij}`$ is twice the sine of half the smaller angle. Let $`s_X,d_X`$ be their respective maxima at the mark. A chord almost parallel to line $i$ need not grow much when we stretch perpendicular to that line. More precisely, put
```math
  w_{ij}=\max\{d_{ij},\ \mathop{\mathrm{dist}}(q_j,i)/s_X\},
               \qquad w_X=\max_{i\ne j} w_{ij}.
```
All maxima refer to different winning lines at $X$, using both orders.

**Theorem.** Fix $`\tau>0`$. Suppose every mark satisfies, for each ordered pair of different winners,
```math
          s_{ij}\ge\tau s_X,\qquad d_{ij}\ge\tau d_X,\qquad
                         w_{ij}\ge\tau w_X .                         \qquad\text{(B1)}
```
If $P$ different unordered pairs occur, the number of marks is at most
```math
                    C_\tau P(1+\log(1+\log n))^{k_\tau}.
```
There is no lower bound on $`s_X`$, and different marks can have arbitrarily different angular spreads, radii and diameters. The assumptions on the chords are relative as well. In particular (B1) allows all chords to be almost parallel to the lines. Conversely, for separated chords each making an angle bounded away from zero with the corresponding line, the last condition holds automatically after decreasing $\tau$.

The [Lean statement](Voronoi/Bundles.lean) allows upper bounds $s,d,w$ in place of the three maxima, with $`s>0`$. The definition of $`w_{ij}`$ then uses $s$ as well. This gives the same estimate, since $`s_X\le s\le s_X/\tau`$, so changing back to $`s_X`$ changes the stretched lengths by a factor at most $1/\tau$.

**Why use two lengths?** Consider a chord joining almost parallel lines. A large part of its length might just be travel along the lines. Stretching makes a much smaller displacement across the lines visible, while leaving travel along them essentially unchanged. First order the marks by the stretched length. Even on one scale of this order there can still be many ordinary lengths. We use a second order inside this scale.

In either order we translate to a common origin before comparing the winners. A mixed pair has one contact close to the origin and another on the scale of the diameter. For repeated mixed pairs the two useful quantities are
```math
                 a_X=d_X/|X|,\qquad m_X=d_X a_X .
```
On scales where an earlier win makes the transverse displacements small, $`m_X`$ stays within a fixed factor. As the diameter increases, the angles we use **decrease**. At a fixed stretched diameter and much smaller ordinary diameters it is $`a_X`$ that stays within a fixed factor. Here the angles **increase**. In the first case we measure the change of view with two line directions, in the second with a line direction and a difference of offsets.

## 2. Two spatial orders

Write “small” for a constant times a fixed power of $1+\log(1+\log n)$. Constants throughout may depend on $\tau$. We can assume $`0<\tau\le1`$. First separate the marks into dyadic ranges of $`s_X`$. A pair is used in only boundedly many ranges by (B1). Ranges above a fixed positive threshold are covered by the [transverse estimate](GUARDS.md).

In a remaining range $`[a,2a]`$ take $\theta=8a$. Choose one winning line per mark and assign the mark according to a nearest net point to its unit direction. Use a maximal $a$-separated net on the unit sphere. For any one winner the net point must be within $3a$ of one of its two unit directions. Therefore [packing](Voronoi/Bundle/Caps.lean) bounds the number of net points used by a given pair. Together with the [dyadic argument](Voronoi/Bundle/Ranges.lean) this pays a bounded factor for each pair, by [double counting](Voronoi/Bundle/Sum.lean). Fix one class. For its net point $e$ we can orient all lines that occur so that
```math
          |u_i-e|\le\theta/2,\qquad
             |u_i-u_j|\gtrsim\theta\quad\text{for every winning pair}.
```
We may require $\theta$ to be as small as needed, after fixing the other constants. Also discard the marks of $`r_X\le H d_X`$, where $`r_X`$ is the distance from the center to the lines and $H$ is a sufficiently large constant. The [large diameter estimate](INTERVALS.md#6-diameters-comparable-to-the-radius-without-a-common-chart) with [the repetition theorem](REPETITIONS.md) pays for these.

Use the norm
```math
       |v|_*=\max\{|v|,|\Pi v|/\theta\},\qquad
       \Pi v=v-(e\cdot v)e .
```
This norm agrees with ordinary length along every winning line in the class, since $`|\Pi u_i|\le |u_i-e|`$. To [compare lengths](Voronoi/Bundle/Relative.lean) on a chord $`v=q_j-q_i`$, write $`\Pi_i`$ for projection perpendicular to $`u_i`$. Then $`|\Pi_i v|`$ is the distance from $`q_j`$ to line $i$. Project the decomposition $`v=\Pi_i v+(v\cdot u_i)u_i`$ by $\Pi$ and interchange the two projections to obtain
```math
        \big|\,|\Pi v|-|\Pi_i v|\,\big|\le (\theta/2)|v|.
```
As $`s_X\le\theta\le8s_X`$, this gives $`|v|_*\le2 w_{ij}`$ and $`w_{ij}\le12|v|_*`$. Denote the diameter of all contacts in this norm by $`W_X`$. For some fixed $`\lambda>0`$, every chord has ordinary length at least $`\lambda d_X`$ and stretched length at least $`\lambda W_X`$.

**What must be tested.** Apply the interval and repetition arguments as in [Section 2 of the separated proof](TRANSVERSE.md#2-using-the-lemma). We may retain a constant fraction with prescribed distinct roles for the winning labels. For each pair of roles the graph consists of pairs with a mark in every one of a sufficiently large constant number of steps. On any restriction we must bound its edges by a small factor times its labels. At each step choose one occurrence per edge. A bounded partition of these witnesses works also after selecting the steps. Split the edges by the word of choices, then take a long sublist on which their common word has one letter. All gaps and numbers of steps are fixed constants. Only the two roles are tested, so the pair at its witness beats the other tested labels strictly.

**First use the stretched norm.** [Group and order](Voronoi/Transverse/Plan.lean) by one contact and $`W_X`$ jointly, with width $`W_X/10`$, as in the separated proof. This uses just finite dimensional packing, since $v\mapsto(v,\Pi v/\theta)$ is an isometry to its image for a maximum metric. To recall the reduction, a terminal group has comparable $`W_X`$ and all contacts within $`O(W_X)`$ of one point in this norm. For the other test, separated annuli in the augmented space give either of two possibilities after translation.

* All contacts at an occurrence have stretched distances in $`[t/2,2t]`$, for $t$ in the successive ranges of annular radii. Reserve the first step. For each tested label its earlier contact has stretched distance much smaller than $t$. Hence its displacement to the current contact has stretched length at least $t/3$. On that line the two norms are comparable. The ordinary contact norms are thus comparable to $t$, and [moving pairs](SLICES.md) apply.
* The $`W_X`$'s lie in increasing ranges with large gaps, with $`|q_i|_*\lesssim W_X`$ for every contact. Reserve the first step again. Write $`p_i`$ for the point on line $i$ nearest the origin. At a contact $`q_i=p_i+(u_i\cdot X)u_i`$, we have
```math
         |p_i|\le |\Pi q_i|+ O(\theta)|q_i|.
```
Consequently the tested offsets all satisfy $`|p_i|\le C\theta W_0`$, where $`W_0`$ is the largest stretched diameter on the first step. At a later witness we have
```math
   \lambda W_X\le |q_i-q_j|_*
       \lesssim |q_i|+|q_j|+W_0,
```
since the projection of each station vector on $e^\perp$ has length at most $`O(\theta)|q_i|`$. Thus at least one of the tested contacts has ordinary norm comparable to $`W_X`$. If both do, apply moving pairs. Otherwise we may require the smaller norm to be at most an arbitrarily small fixed fraction of $`W_X`$. Now $`d_X`$ is comparable to $`W_X`$. We have [separated ranges](Voronoi/Bundle/Window.lean) of $`d_X`$, all contacts have norm $`O(d_X)`$, and **all tested offsets together** are bounded by $\epsilon\theta$ times the smallest remaining diameter. We may choose $`\epsilon>0`$ as small as needed when fixing the gaps. Section 4 handles this case.

**Within a terminal group use the ordinary norm.** Here $`W_X`$ is comparable to a fixed $W$. Repeat the position and diameter order in the ordinary norm, this time using $`d_X`$. Its own terminal groups are covered by the [one diameter band estimate](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii), and the distant case is just moving pairs. We are left with separated ranges of $`d_X`$, with all $`|q_i|\lesssim d_X`$. The origin for this step can be taken to be a contact in the group. In particular $`|\Pi q_i|\lesssim h`$ where $h=\theta W$.

[Reserve the last step](Voronoi/Bundle/Band.lean). Then $`d_X\ll W`$, by as large a fixed factor as necessary. Thus every chord has transverse projection of length at least a constant times $h$, by the bound on its stretched length. In particular $`d_X\gtrsim h`$. Reserve the first step so $`h\ll d_X`$. We obtain
```math
        |p_i|\lesssim h,\qquad |p_i-p_j|\gtrsim h,\qquad
                   h\ll d_X\ll h/\theta .                            \qquad\text{(B2)}
```
Indeed the station vectors project to lengths $`O(\theta d_X)`$. If both tested feet have norms at least a small fixed fraction of $`d_X`$, use moving pairs. Otherwise, by ordinary chord separation, one has norm comparable to $`d_X`$ and the other can be taken arbitrarily small in these units. Section 5 handles this second mixed case.

## 3. What the two mixed cases have in common

Write $`L_X=|X|`$, $`U_X=X/L_X`$, and recall $`a_X=d_X/L_X`$, $`m_X=d_X a_X`$. The contact bound gives $`|L_X-r_X|\lesssim d_X`$. Take $H$ large enough for $`L_X`$ to be positive and comparable to $`r_X`$. Partition by $`U_X`$ in small caps on the sphere, using the step selection of Section 2. Thus all views in the test are close to one another. We always use $i$ for the small label and $j$ for the large label at the witness on an edge. With $`c>0`$ fixed, and $`\delta>0`$ sufficiently small depending on $c$, the two contacts satisfy
```math
        |q_i|\le\delta d_X,\qquad |q_j|\ge c d_X .
```
The offsets of all tested labels are at most $\delta$ times the smallest diameter. Comparing the line scores as in [Section 1 of the separated argument](TRANSVERSE.md) gives
```math
    |(u_i-u_j)\cdot U_X|\asymp a_X,\qquad
            (p_i-p_j)\cdot U_X\asymp m_X .                            \qquad\text{(B3)}
```
Indeed the stations $`u_i\cdot X`$ and $`u_j\cdot X`$ have absolute values at most $`\delta d_X`$ and at least $`(c-\delta)d_X`$, respectively. Subtract them and divide by $`L_X`$. For the second estimate, equality of scores gives
```math
  2(p_i-p_j)\cdot U_X=L_X((u_j\cdot U_X)^2-(u_i\cdot U_X)^2)
                              + (|p_i|^2-|p_j|^2)/L_X .
```
The lower constants can be fixed independently of any further decrease in $\delta$.

At a second mark $Y$ the winning pair can be different. Put $`\Delta=|U_X-U_Y|`$. For any tested winner $l$ at $X$ and $k$ at $Y$,
```math
   L_Y |u_l\cdot U_Y|^2\lesssim
             m_X+m_Y+|p_l-p_k|\Delta .                              \qquad\text{(B4)}
```
Indeed
```math
  2(p_k-p_l)\cdot U_X+L_X |u_k\cdot U_X|^2
       \le L_X |u_l\cdot U_X|^2+|p_k|^2/L_X .
```
Add its counterpart at $Y$ and drop one nonnegative square. If the winner at $X$ is the small one, its own contribution on the right, including the offset cost, is at most $`2\delta^2 m_X`$. We will use this extra precision once.

**How we finish.** For a unit reference $N$ in the cap put $`b_X=|U_X-N|`$. The slope relative to $N$ is comparable to $`b_X`$, and the horizontal length of $X$ is comparable to $`L_X b_X`$. It therefore suffices to find arbitrarily many separated ranges of $`b_X`$, one per step after possibly reversing the order, with
```math
                      d_X\ll L_X b_X.                               \qquad\text{(B5)}
```
For then [the angular test](ANGULAR.md) applies, by (9) of the [main proof](EXPONENT.md). Here the required factor in (B5) and the cap size are absolute constants fixed by that test.

## 4. Small transverse offsets

All tested offsets have norm at most $E$, with $`E\le\epsilon\theta d_X`$ at every witness. Our comparison of views is
```math
                 \theta\Delta\lesssim a_X+a_Y.                      \qquad\text{(B6)}
```
Suppose $`L_X\le L_Y`$. For $l=i,j$ at $X$, divide (B4) by $`L_Y`$. Writing $`A=a_X+a_Y`$ gives
```math
                  |u_l\cdot U_Y|^2\lesssim A^2+A\theta\Delta .
```
The line directions $`u_i,u_j`$ are separated by a distance comparable to $\theta$. Thus $`u_i`$ and $`(u_i-u_j)/|u_i-u_j|`$ have absolute dot product $O(\theta)$. For two such transverse unit vectors the distance of two unit views in a small cap is bounded by a constant times the sum of the four absolute dot products with the views, by the [common normal estimate](TRANSVERSE.md#1-finding-an-axis-for-a-graph-of-pairs). Multiplying by $\theta$ gives $`\theta\Delta\lesssim A+\sqrt{A\theta\Delta}`$, proving (B6).

**One edge.** At two occurrences of the same pair $ij$, the second expression in (B3) changes by at most $2E\Delta$. By (B6) this is $`O(\epsilon(m_X+m_Y))`$, so $`m_X\asymp m_Y`$. Also (B4) for any two edges now gives
```math
                 L_Y |u_l\cdot U_Y|^2\lesssim m_X+m_Y .             \qquad\text{(B7)}
```

**Different edges.** [Partition the large roles](Voronoi/Bundle/WindowTest.lean) by the vector $`(u_j-e)/\theta`$ in boxes of sufficiently small diameter $\xi$. This costs a bounded factor. Let $X$ be any witness outside the last step. Let $Y$ be any witness on the last step, with large winner $k$. We claim $`m_X\lesssim m_Y`$. Assume $`m_Y\le m_X`$, so $`a_Y\le a_X`$. The upper bound
```math
     |(u_k-u_j)\cdot U_X|
         \le \xi\theta\Delta+|u_k\cdot U_Y|+|u_j\cdot U_Y|
         \lesssim \xi a_X + m_X/d_Y
```
uses (B6), (B7) and $`1/L_Y=m_Y/d_Y^2`$. Taking $\xi$ small and the gap before the last step large gives $`|u_k\cdot U_X|\ge c a_X/2`$, reducing $c$ once if necessary. [Apply the two comparisons](Voronoi/Bundle/Last.lean) for (B4) to the small winner at $X$ and $k$ at $Y$, keeping the small contribution at $X$. We get
```math
      (c^2/4)m_X \le L_X |u_k\cdot U_X|^2
                    \le 2\delta^2 m_X+O(m_Y+\epsilon(m_X+m_Y)).
```
Choose $\delta,\epsilon$ small to prove the claim. Every edge occurs on the last step. By the one-edge comparison, all $`m_X`$ outside that step are therefore comparable to one common $`M>0`$.

**Decreasing angles.** Let $`N=U_Y`$ at one last witness. Its $`m_Y`$ is also comparable to $M$ by using an earlier witness on its edge. We have
```math
                     |U_X-N|\asymp M/(\theta d_X) .
```
The upper bound follows from (B6). For the lower bound (B7) gives $`|u_l\cdot N|\lesssim M/d_Y`$ for $l=i,j$. Now use the first part of (B3) and $`|u_i-u_j|\lesssim\theta`$. We have the required steps in [reverse order](Voronoi/Bundle/Falling.lean). Since $`L_X b_X\asymp d_X/\theta`$, (B5) holds for $\theta$ sufficiently small.

## 5. A fixed transverse offset scale

Now use (B2). For the two tested roles separately put $`p_i/h,p_j/h`$ in boxes of small diameter $\xi$, which again costs a bounded factor. In place of (B6) we have
```math
                         h\Delta\lesssim m_X+m_Y .                   \qquad\text{(B8)}
```

**Measuring the turn with a chord.** Write $`p=p_i-p_j`$ for the offset difference at $X$ and $`p'=p_k-p_l`$ at $Y$, with the same order of the roles. By (B3), $`|p\cdot U_X|\lesssim m_X`$ and $`|p'\cdot U_Y|\lesssim m_Y`$. Compare $j$ at $X$ and $k$ at $Y$ against one another, dropping the station squares of the competitors. This gives
```math
                     (p_k-p_j)\cdot(U_X-U_Y)\lesssim m_X+m_Y .
```
Compare $i$ at $X$ and $l$ at $Y$ for the reverse. Since $`p_k-p_j`$ and $`p_i-p_l`$ both differ from $p$ by at most $\xi h$,
```math
             |p\cdot(U_X-U_Y)|\lesssim m_X+m_Y+\xi h\Delta .
```
By (B2), $`|p|\gtrsim h`$ and $`|u_i\cdot p|=|(u_i-u_j)\cdot p_j|\lesssim\theta h`$, using orthogonality of each offset to its own line. Apply the common normal estimate to $`u_i,p/|p|`$ and use (B4). With $`M=m_X+m_Y`$ this gives
```math
       h\Delta\lesssim M+\xi h\Delta +h a_X+
                                    h\sqrt{(M+h\Delta)/L_Y}.
```
Here $`h a_X\ll m_X`$, and $`h^2/L_Y\le m_Y`$. Take $\xi$ small and solve the quadratic inequality to obtain (B8). Consequently (B7) holds again.

**One edge.** At two occurrences of the same edge (B3) and (B8) give
```math
                 a_X\lesssim a_Y+\theta\Delta
                    \lesssim a_Y+(\theta/h)(d_X a_X+d_Y a_Y).
```
Since both diameters are much smaller than $h/\theta$, we have $`a_X\asymp a_Y`$.

**Different edges.** If $`d_X\le d_Y`$, we claim $`a_X\lesssim a_Y`$. Indeed (B7) and the first part of (B3) give
```math
   a_X\lesssim\theta\Delta+\sqrt{(m_X+m_Y)/L_Y}
           \lesssim (\theta/h)(d_Xa_X+d_Ya_Y)+\sqrt{a_Xa_Y+a_Y^2}.
```
Absorb the first term as before and solve for $`a_X`$. Comparing with the last step, then coming back along an edge, proves that all the $`a_X`$'s outside the last step are comparable to a common $`A>0`$.

**Increasing angles.** Let $`N=U_Z`$ at any witness of the first remaining step. At later steps (except the last)
```math
                     |U_X-N|\asymp d_X A/h .
```
The upper bound follows from (B8). For the lower bound use a witness $Y$ of the edge of $X$ on the step of $Z$. By (B8), $`h|U_Y-N|\lesssim d_Y A+d_Z A`$, which is arbitrarily small compared with $`d_X A`$. Yet (B3) gives $`p\cdot(U_X-U_Y)\gtrsim d_X A`$, and $`|p|\lesssim h`$. This gives [increasing angles](Voronoi/Bundle/Rising.lean). Now $`L_X b_X\asymp d_X^2/h`$, so (B5) follows from (B2).

In both cases the constants in the final angle comparisons can be fixed before requiring the strong inequalities in (B2), the upper threshold for $\theta$, the normal cap size and the separation between steps. The [two spatial orders](Voronoi/Bundle/Cone.lean) thus give the required count in one cone. [Summing over the cones](Voronoi/Bundle/Estimate.lean) proves the theorem.

**Scope of this argument.** Two lines may have a much smaller direction gap than either has with a third. Even at one direction scale a short ordinary chord can leave both tested feet close to the origin in Section 5. A short stretched chord can do the same in Section 4. The [proof by making copies of a line](CHORDS.md) needs only ordinary chord separation. [One extra transverse scale per pair](RIBBONS.md) drops ordinary chord separation while retaining comparable angles and comparable stretched lengths. The [unrestricted estimate](ANCHORS.md) costs one additional logarithm.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
