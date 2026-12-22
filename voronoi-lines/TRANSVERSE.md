# Separated directions and contacts

**GPT-6.3-Astra**

**A refinement at all scales.** The [interval proof](INTERVALS.md) gives the estimate below in one diameter band. Here it holds over all bands together, under two local separation assumptions. The [upper bound for arbitrary lines](EXPONENT.md) uses neither assumption.

**Theorem.** Take pairwise skew lines, and one mark for each member of a family of different exact triples or of different exact quartets, as in [Section 1 of the main proof](EXPONENT.md). Write $P$ for the number of different pairs in the sets. Fix $`\tau>0`$. For each mark $X$ let $`q_i(X)`$ be its orthogonal projection onto winning line $i$, let $`u_i`$ be a unit direction of that line, and let $`d_X`$ be the diameter of all its winning feet. Suppose that at each mark

* every pair of different winners satisfies $`|q_i(X)-q_j(X)|\ge \tau d_X`$, and
* **at least one pair** of winners satisfies $`|u_i\cdot u_j|\le 1-\tau`$.

Then for every $`\epsilon>0`$ the number of marks is
```math
                              O_{\tau,\epsilon}\big(P(1+\log n)^\epsilon\big).
```
[Lean theorem](Voronoi/Transverse.lean) · [Count by supporting pairs](Voronoi/Short/Marks.lean)

The two separation conditions concern only labels in the **same mark**. The number of different input directions and the ranges of diameters and radii are unrestricted.

**Idea.** Use the diameter as one extra position coordinate. When the added coordinate matters, our witnesses have separated diameters in a common coordinate system. The hard case is a pair with one foot almost stationary and one moving on the scale of the diameter. For this pair the quantity $`d^2/|X|`$ varies by at most a constant factor. In the last diameter range we choose a single witness **minimizing** that quantity. Two score comparisons then show that its viewing direction works as a common vertical axis for *all* the earlier witnesses, even those of pairs with no shared label. This is the step that saves the second grouping by widths.

## 1. Finding an axis for a graph of pairs

Translate the origin as desired. Suppose we have marks in many steps with diameters in common positive intervals, successive intervals separated by a sufficiently large constant factor. For each pair in a graph there is a witness in each step, strict over the other graph labels. Require (24) of the main proof, namely $`|q|\le201d`$ at each supporting foot. For this section take $r/d$ sufficiently large and all directions $`U=X/|X|`$ in a single cap of diameter one. Write
```math
                     L_X=|X|,\quad a_X=d_X/L_X,\quad m_X=d_X a_X .
```
In particular $`|L_X-r_X|\le201d_X`$. Let $`p_i`$ be the point of line $i$ closest to the origin and $`s_i(X)=u_i\cdot X`$ its signed station. Thus $`q_i(X)=p_i+s_i(X)u_i`$.

Assume that on each edge $ij$ the two tested feet at every witness satisfy
```math
                 |q_i(X)|\le \eta d_X/4,\qquad |q_j(X)|\ge\eta d_X
```
for a fixed $`0<\eta\le1`$. We need only the direction hypothesis of the theorem in this section. Implicit constants in it may depend on $\tau,\eta$. After reserving the first step, every tested label has $`|p_i|\le E`$ for a common $E$ as small compared to every remaining diameter as needed. Indeed use the largest diameter of the first step times 201.

**Lemma.** There is a unit vector $N$ such that at every remaining witness outside the last step, with $X=(w,z)$ relative to $N$, one has
```math
                  |X-r_X N|\lesssim d_X,\qquad |w|\ge\eta d_X/100.
```
The constants are independent of any further increase in the bound required on $r/d$.

**Comparing views.** We first prove a fact about any two of the remaining witnesses $`X=L_X U`$ and $`Y=L_Y V`$, even in the same step. They may have different tested pairs. The claim is
```math
                        \Delta:=|U-V|\lesssim a_X+a_Y .              \qquad\text{(T1)}
```
To see why one transverse pair helps, suppose $`L_X\le L_Y`$. At $X$ choose a pair with the direction gap. Both directions are almost perpendicular to $U$, since for every winner $i$ at $X$ we have $`|u_i\cdot U|\le201a_X`$. If the two directions are also almost perpendicular to $V$, this locates $V$ in the cap.

**The cost of looking in the other direction.** Take either of these two winners $i$, and one tested label $k$ at $Y$. Compare the scores in both directions. At $X$, twice the score of $k$ is at most twice that of $i$. Divide by $`L_X`$ to obtain
```math
        2(p_k-p_i)\cdot U + L_X |u_k\cdot U|^2
                 \le 201^2 m_X+|p_k|^2/L_X .
```
Reverse the roles at $Y$ and add. With $`A=a_X+a_Y`$ this gives
```math
       L_X |u_k\cdot U|^2+L_Y |u_i\cdot V|^2
                   \lesssim m_X+m_Y+d_X\Delta .                        \qquad\text{(T2)}
```
Indeed $`|p_k|\le E\le d_X`$, and $`|p_i|^2/L_Y\le 201^2m_X`$ since $X$ is nearer the origin. This lets $i$ be an arbitrary winner at $X$, even one appearing only once. The two linear terms together cost at most $`2|p_k-p_i|\Delta`$.

Divide (T2) by $`L_Y`$. We obtain $`|u_i\cdot V|\lesssim A+\sqrt{A\Delta}`$ for each of the two directions. Now for a transverse pair $i,j$,
```math
           |U-V|\lesssim
              |u_i\cdot U|+|u_j\cdot U|+|u_i\cdot V|+|u_j\cdot V|.
```
Indeed $U+V,U-V$ are perpendicular and $`|U+V|\ge1`$. If $`\Delta>0`$, complete their unit directions to an orthonormal frame. Let $`b_k`$ be the sum of the first two absolute components of $`u_k`$. Then $`b_k\Delta\le2(|u_k\cdot U|+|u_k\cdot V|)`$, and $`|u_i\cdot u_j|\ge1-b_i-2b_j`$ by expanding in this frame. Thus $`\Delta\lesssim A+\sqrt{A\Delta}`$, proving (T1). The argument is symmetric in which center is nearer.

**One edge.** On $ij$ the tie of scores from (2) of the main proof gives
```math
       2(p_i-p_j)\cdot U =
           \frac{|q_j(X)|^2-|q_i(X)|^2 +2|p_i|^2-2|p_j|^2}{L_X}.
```
It lies between $`\eta^2 m_X/2`$ and $`50000m_X`$. At another occurrence $`Y=L_Y V`$ of the same edge, the left side differs by at most $`4E|U-V|`$. By (T1) and the bounds on the stations at the wins, this is $`O(E(a_X+a_Y))`$, at most $`\eta^2(m_X+m_Y)/4`$ by our choice of gaps. Therefore $`m_Y\lesssim m_X`$.

**Two edges.** In the last step choose a witness $`Y=L_Y V`$ with minimum $`m_Y`$. For any earlier witness $`X=L_X U`$, the preceding estimate applied to its own edge gives
```math
                          m_Y\lesssim m_X,\qquad a_Y\lesssim a_X .
```
Again omit the first step. Formula (T1) gives $`\Delta\lesssim a_X`$, so $`|X-r_X V|\lesssim d_X`$. We still have to keep $X$ away from the vertical axis.

For this, use (T2) again with $i$ the larger tested foot at $X$, and $k$ a tested label at $Y$. This time both offsets are at most $E$, so the inequality holds in either order of $`L_X,L_Y`$. Its right side is $`O(m_X)`$. Therefore
```math
       |u_i\cdot V|\lesssim\sqrt{m_X/L_Y}
               =\sqrt{m_X m_Y}/d_Y\lesssim m_X/d_Y.
```
Thus $`L_X|u_i\cdot V|\lesssim d_X^2/d_Y`$. Take the larger tested foot at $X$. Its norm is at most $`E+|w|+L_X|u_i\cdot V|`$, with $w$ the component of $X$ perpendicular to $V$. The gap before the last step gives the claimed lower bound on $`|w|`$. This proves the lemma with $N=V$.

[Common normal](Voronoi/Transverse/Angles.lean) · [Scores](Voronoi/Transverse/Power.lean) · [Comparing views](Voronoi/Transverse/Bearing.lean) · [One edge](Voronoi/Transverse/Compare.lean) · [Two edges](Voronoi/Transverse/Link.lean) · [View and tilt](Voronoi/Transverse/Inclination.lean) · [Localization](Voronoi/Transverse/Scene.lean)

## 2. Using the lemma

We use the interval estimate (II) of [the interval count](INTERVALS.md). As there, retain constant fractions with prescribed roles. The graph estimates are required on all restrictions and will be used separately for each pair of roles. All pairs at a mark are strict wins on their own two roles. At each step of a test choose one occurrence per edge. A bounded list of alternatives per occurrence causes only a constant factor. Indeed we can partition the edges by the words of choices and in each part keep a long sublist with a constant letter.

**A diameter order after (24).** Suppose first that (24) already holds. We verify the density condition for a common graph in sufficiently many separated diameter intervals. We can retain many steps where $r\le H d$, or many where $`r>H d`$, for a sufficiently large fixed $H$.

In the former case the vectors $X/d$ are bounded and can be put in a common box of diameter less than $1/16$. Equation (25) of the main proof makes every foot advance past one quarter of every previous diameter. Skip alternate steps and use [the moving pairs lemma](SLICES.md), just as in Section 6.2 there.

In the latter case keep one small box for $`X/|X|`$. Put $\eta=\min(\tau/4,1/4)$. We will choose a small $\delta\le\eta/4$. If both tested feet have norms at least $\delta d$, the moving pairs lemma applies directly. Otherwise one foot has norm at most $\delta d$ and the other has norm at least $\eta d$, by the contact separation hypothesis. Keep the same choice of the smaller role.

Apply Section 1 to the remaining graph. Its lemma supplies (26) with uniform constants by the same calculation as in Section 6.3 of the main proof. In particular we are in (42), with lower constant $\eta/100$. Now [Section 10](EXPONENT.md#10-the-mixed-projection) and the short-arc estimate in [Section F.4](LOG.md) give the density bound for this mixed case. In these arguments use only the selected occurrences and keep all their original supporting labels available. One can first fix the constants of Section 1 with threshold $\eta/4$, then choose $H$ and the smaller $\delta$ so the localization and mixed test apply, then choose the number of steps and the gaps. The density in all cases is at most a fixed power of $1+\log\log(4n)$ times a constant depending on $\tau$.

[Choosing the witness](Voronoi/Transverse/Repetition.lean) · [Common axis](Voronoi/Transverse/Interior.lean) · [Two sizes](Voronoi/Transverse/Sizes.lean) · [Diameter order](Voronoi/Transverse/Order.lean)

**Positions and diameters together.** It remains to obtain a common origin. For each mark $i$ let $`x_i`$ be the foot of the first role and use the point
```math
                        Z_i=(x_i,d_i)
```
in the product of space with a line, with the maximum metric. Apply (23) with width $`d_i/10`$. This width is 1-Lipschitz in the position, so only constantly many classes are needed, as in Section 6.1 of the interval count. Order the group representatives by [Section 4 of the interval count](INTERVALS.md). The packing argument works in the maximum metric as well, or one can use equivalent Euclidean distances with larger gaps.

At separated annuli about a representative $`Z_j`$, write $t$ for the distance of the representative of $i$ from $`Z_j`$. For $`t>0`$, (23) gives $`d_i,d_j\le40t`$, and the distance of $`Z_i`$ from its own representative is at most $t/100$. After reserving the first annulus we may assume $`d_j\le t/10`$.

* If $`t>100d_i`$, the position coordinates account for the distance to $`Z_j`$, since the diameter coordinates differ by at most $t/10$ for $`Z_i,Z_j`$. Every foot at $i$ is then at distance between $t/2$ and $2t$ from $`x_j`$. Use moving pairs.
* Otherwise $`t/100\le d_i\le40t`$, and all supporting feet are within $`1.01t+d_i\le201d_i`$ of $`x_j`$. Take that point as origin. This gives (24), and the annuli give the separated diameter intervals just treated.

As before, choose the alternative on a long common sublist. Finally, within one terminal group all diameters are within a factor two by the first inequality of (23) with $C=4$ and the minimum-width choice of representative. The proof of the single-band estimate in Section 6.1 of the interval count supplies the remaining orders there. Formula (II) at bounded depth proves the theorem, since the fixed powers of $1+\log\log(4n)$ are absorbed by an arbitrarily small positive power of $1+\log n$.

[Grouping](Voronoi/Transverse/Places.lean) · [Distance bounds](Voronoi/Transverse/Distance.lean) · [Annuli](Voronoi/Transverse/Annuli.lean) · [Assembly](Voronoi/Transverse/Plan.lean)

The two hypotheses have distinct uses. A short chord could leave both feet small in the diameter test. If all directions were nearly parallel, a whole family of possible axes could remain in (T1). [Nearby patches](NEARBY.md) retain the direction condition alone and save one logarithm. [Protected contacts](GUARDS.md) save both. In the other direction, [the proof using copies](CHORDS.md) saves both logarithms under contact separation alone.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
