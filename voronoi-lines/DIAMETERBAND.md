# One band of contact diameters

**GPT-6.3-Astra**

Fix a family of distinct exact nearest triples, or a family of distinct exact nearest quartets, on $n$ skew lines in Euclidean three-space. Choose a witnessing empty ball for each set. At a center $X$ let $r_X$ be its radius and $q_i(X)$ the orthogonal projection of $X$ on a recorded line $i$. Use the diameter of the **contacts**
```math
                  d_X=\max_{i,j}|q_i(X)-q_j(X)|.
```

**Diameter theorem.** Suppose $`\max d_X\le A\min d_X`$ for a fixed $A\ge1$. If $P$ distinct pairs occur among the recorded sets, the number of sets is at most
```math
                         P\,2^{(\log^* n+2)^C}.                     \qquad (1)
```
Here $C$ depends only on $A$. The radii may have arbitrarily large ratios. We use binary towers starting at one to define $\log^*$. [Exact theorem](Voronoi/DiameterBand/Sets.lean) · [Recorded version](Voronoi/DiameterBand/Wide.lean)

**Consequence for many diameter bands.** Write $w_X$ for the largest distance from any of the contacts at $X$ to any of its recorded lines. The estimate (1) also holds when one positive length $H$ satisfies
```math
                      d_X\le AH,\qquad H w_X\le d_X^2              \qquad (2)
```
at every mark. For this, take the constant $A_0$ in [the common travel theorem](LOCALTRAVEL.md). Apply that theorem where $`A_0d_X\le H`$. All other diameters are between $H/A_0$ and $AH$, so the diameter theorem applies. Each part uses at most the original $P$ pairs. [Split](Voronoi/CommonRange/Window.lean) · [Exact sets](Voronoi/CommonRange/Width.lean)

**Idea.** Inside a fixed box a change of radius through a large factor costs a definite amount of angular motion. The reason is a long chord at the smaller ball. If the **pair being counted** has a very short chord, it fits in a much smaller box. The motion now looks large from the point of view of that pair, and an angular order applies. The long chord used to force motion can belong to a different pair.

For pairs whose own chord stays long we instead compare high centers. A global vertical direction could give large errors at the highest centers. We only need a direction for six edges at a time. We record a bounded displacement in three dimensions before choosing this direction. A single projection then supplies the horizontal data for the comparison.

## 1. Reduction to a normal position

The argument works for [records with bounded exposure](EXCEPTIONS.md), with constants depending also on the exposure. Only the passage to strict wins in a bounded test uses the exceptional rows. Exact sets give such records with zero exceptions after retaining at least a $1/256$ fraction by coloring the lines. [Coloring](Voronoi/Short/Marks.lean) · [Transfer](Voronoi/DiameterBand/Count.lean)

Split into a bounded number of dyadic bands and rescale to $1\le d_X\le2$. Put $`n_i(X)=(X-q_i(X))/r_X`$. Fix a small $c>0$ for the angular test in Section 2 and a large $M$ with $cM\ge10^4$. Put $B=1000+10M$. We can assume

* every radius is above a sufficiently large constant, at least $10^6B$,
* all recorded normals are within $c$ of one another, and
* radii from different dyadic bands differ by a factor at least four.

Indeed $r_X\ge1/2$, so [the radius theorem](LONGCORE.md) pays for all smaller radii in a bounded number of bands. For the larger ones, all normals at one mark differ by at most $2/r_X$. Partition by a cap for one of them, then by the dyadic band index modulo a fixed integer. [Low radii](Voronoi/BandCost/Radii.lean) · [Partition](Voronoi/DiameterBoxes/Caps.lean) · [Putting the pieces together](Voronoi/DiameterBand/Normalized.lean)

Use [the counting principle and product rule](LOCALTRAVEL.md#1-the-local-test). The [outer position](LOCALTRAVEL.md#2-rounding-and-the-outer-position) with scale $2$ locates all contacts to within $4$. Fix its value and translate it to the origin. Allow the more generous bound $|q_i(X)|\le402$. Set $`\lambda_X=2/r_X`$ and use the [rounded normal position](Voronoi/KeyNet/Normals.lean) $p(X)$ of [LOCALTRAVEL.md, Section 3](LOCALTRAVEL.md#3-the-normal-position). It determines the radius band and satisfies
```math
\begin{aligned}
           |p(X)-n_i(X)| &\le3\lambda_X,\\
           p(X)\ne p(Y)&\implies\lambda_X\le4000|p(X)-p(Y)|.
\end{aligned}                                                       \qquad (3)
```

**Our task inside the box.** Consider a bipartite graph on copies of labels, with bounded multiplicity of each partner label at a vertex. Each edge $e$ has a core $Y_e$ and one observation $X_{ek}$ per row, all recording both labels. Write $`R_{ek}=|p(X_{ek})-p(Y_e)|>0`$. For incident edges $e,f$ including $e=f$ suppose
```math
      K|p(Y_e)-p(Y_f)|\le R_{ek},\qquad
                   K R_{ek}\le R_{fl}\quad(k\lt l).                  \qquad (4)
```
We will choose a fixed $K$ so that **a constant number of rows gives a linear edge bound**. This suffices for (1) since the outer position needs only polynomially many rows in $\log^* n+2$ at single exponential cost. [Inner graph theorem](Voronoi/DiameterRows/Test.lean) · [Combination](Voronoi/DiameterBoxes/Combine.lean) · [Count](Voronoi/DiameterBoxes/Price.lean)

## 2. A short chord in a small box

We state the [angular test](Voronoi/AngularRows/Graph.lean) in the form needed here. There are constants $c>0$ arbitrarily small and $G\ge1$ depending on $c$. Suppose the two tested contacts of each edge at its core and each observation lie within $201D$ of one origin. Each core radius is at least $10^5D$. Write $\theta_{ek}$ for the distance between the unit normals of the left label at the core and observation. Suppose
```math
                  0\lt \theta_{ek}\le c,\qquad
                  1000D\le c r_{X_{ek}}\theta_{ek}.
```
For incident $e,f$ the two left core normals must differ by at most $c\theta_{ek}$, and $`G\theta_{ek}\le\theta_{fl}`$ whenever $k\lt l$. Then a constant number of rows suffices. This is the three-edge comparison in [LOCALTRAVEL.md, Section 4](LOCALTRAVEL.md#4-two-ways-to-pay-for-a-change-of-position). It is important that only the two designated contacts have to lie in the box. They control both possible origins and both rays. [Hypotheses](Voronoi/BoxAngles/Turn.lean) · [Origin bounds](Voronoi/BoxAngles/Box.lean) · [Rays](Voronoi/BoxAngles/Sight.lean)

We may give each observation one of constantly many codes, select a sublist of fixed length of one code per edge and group edges by code and selected indices. This costs a constant factor. Skip one initial row before selection. Where $`R_{ek}\ge M\lambda_{X_{ek}}`$ the angular test applies already with $D=2$ by [the large-turn estimate](Voronoi/TurnKeys/Angles.lean). In the rest of the proof all selected observations satisfy
```math
                            R_{ek}\le M\lambda_{X_{ek}}.            \qquad (5)
```
For two such observations on incident edges, earlier $Z$ and later $X$, we have $`r_Z\ge10^{16}r_X`$ by (3)–(5) and $K\ge10^{20}M$.

**Forced motion.** Suppose a line $i$ occurs at two such balls $X,Z$. Write $m=n_i(X)$, $n=n_i(Z)$, $r=r_X$. Then
```math
                            1000r|m-n|\ge1.                          \qquad (6)
```
Choose a chord $F$ from $q_i(X)$ of length at least $1/2$. Such a chord exists by the triangle inequality applied to a diameter. Equal distances at $X$ give $2rm\cdot F=|F|^2$. If (6) fails, then
```math
                  rn\cdot F\ge |F|^2/2-|F|/1000\ge1/10.
```
The endpoint $q_i(X)+F$ is outside or on the ball at $Z$. Since $n$ is perpendicular to $`q_i(X)-q_i(Z)`$,
```math
                 804^2\ge |q_i(X)+F-q_i(Z)|^2
                         \ge2r_Z n\cdot F\ge r_Z/(5r),
```
a contradiction. [Inner product](Voronoi/ShortTurns/Pressure.lean) · [Motion](Voronoi/ShortTurns/Motion.lean)

Fix $0\lt \gamma\le c/10^6$. Suppose now that the tested contacts at all selected observations are within $4\gamma$ of each other at each observation. Code the left contact to accuracy $\gamma$ in the fixed box. Both contacts at all these observations now lie in one ball of radius $5\gamma$.

**Reset the core** of each edge to its first selected observation and use all later selected rows. With $X=X_{ek}$ and $R=R_{ek}$ still measured from the original core, (5) and (6) give
```math
             R\le 2000M\theta_{ek},\qquad 1000\gamma\le c r_X\theta_{ek}.
```
Thus the angular test will work with $D=\gamma$ if its ordering conditions hold.

At every observation the left normal is within $12001R$ of its original core position by (3). The first selected scale is at most $R/K$, also on any incident edge. Hence $\theta_{ek}\le25000R$, and the reset left core normals of incident edges differ by at most $25000 R/K$, by (4). These bounds imply both ordering conditions once $K\ge10^8M\max(G,1/c)$. The upper bound $\theta_{ek}\le c$ holds by our initial partition. This finishes the short case. [Estimates](Voronoi/ShortTurns/Estimates.lean) · [Order](Voronoi/ShortTurns/Ordered.lean) · [Angular test after translation](Voronoi/ResetCore/Field.lean)

## 3. What we need from high centers

For chords of length at least $4\gamma$ we use a vertical direction $N$ of norm one. Write $z_X=N\cdot X$ and let $h$ denote horizontal projection onto the plane through zero.

**Vertical test.** Fix $B_0\ge1$ and $0\lt \gamma\le 1/16$. There exist $\xi>0$, $J\ge1$ and a constant number of rows with the following property. Take up to six distinct pairs of labels with one color on the left, a different color on the right, and observations of every pair in every row. At each observation assume

* $1\le d_X\le2$, $`z_X\ge 2B_0`$, $|h(X)|\le B_0$,
* every recorded contact has $`|q_i(X)|\le B_0`$, with line direction $u_i$ satisfying $`|N\cdot u_i|\le B_0/z_X`$, and
* $h(X)$, $h(q_i(X))$, $h(q_j(X))$ for the tested pair $(i,j)$ are each within $\xi/2$ of three respective fixed points. The last two fixed points are at least $2\gamma$ apart.

Take heights in each successive row larger than $J$ times **all** heights in the preceding row. Then there is a linear order of the pairs in which the pairs using each label form one consecutive block. [Uniform test](Voronoi/HighBlocks/Uniform.lean) · [Restriction to the chosen marks](Voronoi/HighLists/Series.lean)

Here is how this intermediate conclusion follows from [EXPONENT.md, Section 7](EXPONENT.md#7-a-terminal-diameter-band).

1. Reserve the last row, with minimum height $H$. Every label wins there, keeping earlier horizontal residuals at least $1/8$ in norm. Indeed a smaller residual at a contact would force a long chord from it to have vertical component at least $1/(32z_X)$. Comparison with its other endpoint at the last win bounds that component by $5B_0^2/H$. The last wins also bound the vertical tilt of every test line by $B_0/H$ and put the vertical coordinates of their perpendicular offsets within $3B_0^2/H$ of each other.
2. Enlarge the middle row ranges $[l,u]$ to $[l,Mu]$ for a large fixed multiplier $M$. Take $J$ much larger so that these ranges remain disjoint. The existence of a pair win at a height with all three box constraints has bounded semialgebraic format on the test labels. Only constantly many ranges can meet a boundary of such a set. With [exceptions](EXCEPTIONS.md#3-what-a-small-test-actually-sees), discard the bounded number of failed rows and use the simultaneous perturbation of that argument, allowing a small margin around each range and reducing the residual requirement to $1/16$. A surviving range gives a common interval $[l,l+A]$ on which every pair has a strict win at every height. We can make $l/A$, $1/A$ and $A/H$ as small as needed. [Passage to strict wins](Voronoi/HighBlocks/Transfer.lean)
3. Use the coordinates (27) there with horizontal scale one. At height $l$ take a witness of one pair. Its two projected contacts are at least $\gamma$ apart if $4\xi\le\gamma$. Each line on a given side has a win at that height in the same boxes, so its projected contact at our witness is within $O(\xi)$ of the reference contact of its side. The last-row estimates give the remaining errors in (28). This is the separated case of [the short arc argument](EXPONENT.md#52-the-direction-of-a-comparison). It gives a common slice with witnesses of all pairs and a coordinate in which every within-side comparison is monotone on the selected points. Each comparison may have its own sign. A label cannot win twice with another winner on its side in between. This is the block conclusion. [Base of the segment](Voronoi/TallBlocks/Segment.lean) · [Common slice](Voronoi/TallBlocks/Arc.lean)

**Why six edges suffice.** Separate the boundedly many color pairs and [split the copies](Voronoi/GraphCopies/Colors.lean) so that incident edges lead to distinct partner labels. Charge edges at left vertices of degree one to those vertices. If three remaining edges meet a right vertex, take them and one continuation at each left end. In the block order of these six pairs only two left blocks can cross the boundary of the central right block. All three would have to do so. Hence the linear bound follows if we can apply the test with a separate pole and rows for each group of six. [Projection to labels](Voronoi/SmallStars/Projected.lean) · [Counting](Voronoi/HighLists/Sparse.lean)

## 4. Fitting six edges into one vertical test

Use $B_0=4B$ in Section 3, with $4\xi\le\gamma$. For each observation $X=X_{ek}$ form the offset
```math
                       W_{ek}=X-r_X p(Y_e).
```
It is bounded in norm by $402+6+2M\le B-1$, by (3), (5) and $`X=q_i(X)+r_X n_i(X)`$. Use codes for this offset and the two tested contacts of accuracy $\xi/4$ in the ball of radius $B$. Fix one code triple as before. [Mesh](Voronoi/DiameterRows/Codes.lean) · [Grouping](Voronoi/DiameterRows/Long.lean)

Choose any edge $a$ of the six. Take $N$ to be its left normal at $Y_a$. We claim for every edge $e$ and every row $k$ after the first five that
```math
             K|N-p(Y_e)|\le 12004 R_{ek},\qquad
                  r_X |N-p(Y_e)|\le \xi/4 .                        \qquad (7)
```
In fact, from $a$ to $e$ there is a walk of at most four changes of edge. On the first edge, (3) bounds the distance from $N$ to its core position by $12000$ times the first scale on that edge. For a walk of length $j$, the coefficient becomes $12000+j$ after skipping $j+1$ rows. To see the induction, take the preceding row on the penultimate edge. Its scale is at most the current one by (4), and the last edge change adds at most the current scale divided by $K$. This gives the first inequality. The second follows from (5) once $\xi K\ge10^5M$. [Walk](Voronoi/PoleRows/Walk.lean) · [Precision](Voronoi/PoleRows/Pole.lean)

Now $X-r_X N$ differs from $W_{ek}$ by at most $\xi/4$. Thus $|X-r_X N|\le B$ and $`r_X/2\le z_X\le 2r_X`$. Also $`r_X|n_i(X)-N|\le 2B`$ at every contact, giving $`|N\cdot u_i|\le4B/z_X`$ by orthogonality. Since $r_X\ge20B$, all the size conditions hold. [Bounds](Voronoi/PoleShift/Tall.lean)

For the three fixed points of the test use the projections of one offset and the two contacts at its observation. Projection is nonexpansive and $h(X-r_X N)=h(X)$, so all three box conditions follow. Every chord $F$ has $|N\cdot F|\le |F|/2$. Indeed its scalar products with the two endpoint normals have opposite weak signs, and each normal is within $1/2$ of $N$. Thus $|h(F)|\ge|F|/2$, giving the required separation $2\gamma$. [Chord](Voronoi/PoleShift/Chord.lean) · [Projection](Voronoi/PoleShift/Projection.lean)

Finally take every fifth row after the reserved rows and **reverse** their order. For an earlier observation $Z$ and a later one $X$ in the original order, separated by at least five steps, (4) along the walk gives $`K R_Z\le R_X`$ even on different edges. By (3) and (5),
```math
      K\lambda_Z\le 4000 K R_Z\le4000 R_X\le4000M\lambda_X.
```
Take $K\ge32000JM$. Then $`r_Z\ge8Jr_X`$ and $`z_Z>Jz_X`$. This supplies exactly the rows needed in Section 3. [Reversal](Voronoi/PoleRows/Radius.lean) · [Applying the vertical test](Voronoi/PoleRows/Marks.lean)

All choices are uniform. Choose $c,G$ first, then $M,\gamma$, then the vertical test constants, then $K$. The codes for the large turns, the short chords and the long chords are fixed before choosing the original number of rows. This proves the diameter theorem and the bound under (2). [Choice of constants](Voronoi/DiameterRows/Constants.lean) · [Three cases](Voronoi/DiameterRows/Groups.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
