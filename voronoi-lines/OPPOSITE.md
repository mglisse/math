# How a short chord controls a turn

**GPT-6.3-Astra**

**The question.** Two lines touch an empty sphere very close together. Can they constrain the position of a second sphere, even if the second sphere touches only one of these two lines?

**The idea.** Use two points of the other line, one on each side of its contact with the first sphere. The second sphere must miss both points. This bounds the absolute value of a component of its normal. If the lines make a sufficient angle, that one component controls the whole turn. A separate use of the angle at widely separated observations also lets us remove a width assumption there.

## 1. Statement

Consider $n\ge1$ pairwise skew lines in Euclidean three-space. Take a family of distinct sets of three or four lines, each realized as the **exact** set of nearest lines at some point $X$. Choose one such point per set. Call it a mark and its nearest lines the winners. Let $P$ count the distinct unordered pairs occurring in these sets.

At a mark, $q_i$ is the orthogonal projection of $X$ on winner $i$, and $r$ is the common distance. Use a unit direction $u_i$ for each line. For each pair of winners define
```math
\begin{aligned}
 L_{ij}&=|q_i-q_j|, & d&=\max L_{ij},\\
 w_{ij}&=\mathrm{dist}(q_j,i), & h&=\max w_{ij},\\
 W_{ij}&=\max(w_{ij},w_{ji}),&
 \sigma_{ij}&=\min(|u_i-u_j|,|u_i+u_j|).
\end{aligned}
```
The maxima defining $d$ and $h$ run over ordered pairs of winners. Call $\alpha=h/d$ the aspect ratio. Write $L,W,\sigma$ for the three quantities attached to one pair.

**[Theorem](Voronoi/Opposite.lean).** Fix $K\ge1$. Suppose that at every mark, each pair satisfies at least one of the following conditions.
```math
\begin{array}{ll}
 \text{Long chord} & d\le K L.\\
 \text{Sufficient width} & \alpha L\le K W\quad\text{and}\quad \sigma d\le K W.\\
 \text{Sufficient angle} & \alpha\le K\sigma.
\end{array}
```
For a quartet, also require that deleting one contact leaves diameter at most $K$ times the original shortest length. Then the number of sets is at most
```math
                     C_K P(1+\log(1+\log n))^{k_K}.
```
The choice of condition can vary even among the pairs at a single mark.

For a triple we need only check a shortest chord, increasing $K$ to at least two. The other lengths are at least $d/2$. The new case is the last one. The gap $\sigma$ may tend to zero along with $\alpha$. Its size compared with $\alpha$ matters because all winning directions are within $3\alpha$ of the direction of a diameter chord after choosing signs. The theorem for [short chords of sufficient width](SHORTCHORDS.md) is now a [corollary](Voronoi/Soft.lean).

## 2. Testing two points

Take a mark $X$ with winners $x,y$ and a mark $Y$ with winner $x$. Write
```math
 m=\frac{X-q_x(X)}{r_X},\qquad m'=\frac{Y-q_x(Y)}{r_Y},
 \qquad \Delta=|m-m'| .
```
Let $L,\sigma$ refer to $x,y$ at $X$, put $Q=q_y(X)$ and $F=\mathrm{dist}(Q,x)$. Orient the lines so that $`|u_x-u_y|=\sigma`$. Assume $\sigma\le1$ and $\Delta\le1$.

**Turn estimate.** Choose any $T>0$ with
```math
        T\ge\max(L,|Q-q_x(Y)|),\qquad 64F\le\sigma T.
```
Then
```math
       \sigma\Delta \le 64\left(\frac{L}{r_X}+\frac{T}{r_Y}\right).
                                                               \qquad\text{(1)}
```
In particular $y$ need not win at $Y$.

**Proof.** For any point $Z$ of any input line, the empty ball at $Y$ gives
```math
            2r_Y m'\cdot(Z-q_x(Y))\le |Z-q_x(Y)|^2.
```
Test $Z=Q\pm T u_y$. Each squared distance is at most $4T^2$. Both normals are perpendicular to $x$, so in scalar products with either we can replace $Q-q_x(Y)$ by the perpendicular from $x$ to $Q$, of length $F$. Its scalar product with $m$ is $L^2/(2r_X)$ by equality at $X$. Thus
```math
        T|m'\cdot u_y|\le 2T^2/r_Y+F\Delta.
```
Here the two choices of sign give the absolute value. Lean uses the equivalent quadratic calculation, completing a square on line $y$. [Distance test](Voronoi/Opposite/Square.lean)

At $X$ we have $`|m\cdot u_y|\le L/r_X`$ since $X-Q$ is perpendicular to $y$. In the plane perpendicular to $x$, the projection of $u_y$ has length at least $\sigma/2$. Two unit vectors at distance at most one in this plane satisfy
```math
        \sigma\Delta\le 16(|m\cdot u_y|+|m'\cdot u_y|).
```
Indeed the difference and sum of the normals are orthogonal, and the sum has length at least one. Resolve the projected direction along these axes when the difference is nonzero. [Planar estimate](Voronoi/Bundle/Frames.lean)

Substitution costs at most $16F\Delta/T\le\sigma\Delta/4$ on the right. Absorb it to get (1). [Turn](Voronoi/Opposite/Turn.lean)

**A convenient consequence.** If also $`10^6 M\alpha_X T\le\sigma d_X`$ with $M\ge1$, then
```math
        10^4 M h_X\Delta \le d_X^2(1/r_X+1/r_Y).                 \qquad\text{(2)}
```
This form has no remaining dependence on the short chord. [Estimate](Voronoi/Opposite/Margin.lean)

## 3. Where to use the estimate

Here is the part of [the short chord argument](SHORTCHORDS.md#2-three-uses-of-a-short-chord) we will reuse. Fix a sufficiently large $M$ for the long chord argument with $M\ge100$, then a sufficiently large $A$ depending on $M,K$, then a sufficiently small $\eta>0$. By [the separated contact bound](CHORDS.md) and [the breadth bound](BREADTH.md) we may assume that the shortest length $\ell$ is below $\eta d/K$ and that $\alpha$ is as small as needed, in particular $\alpha\le 1/M$.

One contact is isolated. The others form a cluster with all lengths between $\ell$ and $K\ell\le\eta d$, by the deletion condition or simply by taking the closest pair for triples. Each chord to the isolated contact has length at least $d/2$ by the triangle inequality. Call the chords within the cluster short. We use a bounded partition by roles, directions and normals. The isolated role is fixed, the signs of the directions realize all the gaps at a mark, and the normals lie in a cap of diameter one.

Each mark gets a path of nested spatial cells about a contact of the shortest chord. The cell sizes go from a small fixed multiple of $d$ down to a fixed multiple of $\ell$. The [two traversals](BRANCHES.md) require the following three facts.

1. Where paths meet, marks sharing a pair have comparable radii.
2. At the top, the long chords admit the test from [Section 6 of SHORTCHORDS](SHORTCHORDS.md#6-the-top-of-a-path).
3. At the bottom, a short pair cannot return many times with widely separated lengths and one foot near a fixed point.

The first fact permits counting at one node by the [single radius band estimate](ENDPOINTS.md#7-a-single-range-of-radii). The other two control repetition across nodes. The [counting lemma](Voronoi/Soft/Model.lean) only needs a constant bound on the number of returns in the third fact.

**Choosing a test on a short chord.** We need either the earlier width argument or (2) to work when the common foot moves a sufficiently small fixed multiple of the diameter. Take $A=64\cdot10^6 M K$.

* If $\sigma d\le A W$, then $\alpha L\le A W$. Indeed this follows from the width condition or from $\alpha\le K\sigma$ and $KL\le d$. The long chord condition is impossible here. The two widths differ by at most $\sigma L\le A\eta W$. Thus for **either** width $G$,
```math
                  \alpha L\le 2A G,\qquad \sigma d\le 2A G.
```
These are precisely the old hypotheses.
* Otherwise $\alpha\le K\sigma$. Choose
```math
                         T=\frac{d}{10^6 M K}.
```
Then $64F\le64W\le\sigma T$ and $10^6 M\alpha T\le \sigma d$. We can ensure $10^6\eta d\le T$. Thus (2) applies whenever the foot on $x$ moves by at most $T-L$.

[Choice](Voronoi/Soft/Pairs.lean) · [Uniform constants](Voronoi/Soft/Constants.lean) · [Tests](Voronoi/Soft/Tests.lean)

## 4. Shared cells and the top of a path

**A common cell.** Take marks $X,Y$ sharing a pair $x,y$. At least one endpoint, say $x$, belongs to the cluster at both marks. Choose a short neighbor of $x$ at each mark, taking $y$ if it belongs to the cluster. We may partition further by a bit per ordered pair of roles for which test is used, and a direction box for the width argument. The number of roles is at most four. The width case follows from [the previous comparison](SHORTCHORDS.md#4-comparable-radii-where-paths-meet). [Partition](Voronoi/Soft/Rays.lean)

In the other case suppose $`r_Y\ge64r_X`$. At a common cell, the displacement of the foot on $x$ and the short length at $X$ are each at most $d_X/(200\cdot 10^6\cdot 2A)$. This follows from the [choice of cell sizes](Voronoi/Clusters/Inside.lean). Apply (2) using the short neighbor at $X$.

To see the contradiction choose a contact at $X$ at distance $D\ge d_X/2$ from $q_x(X)$. It is within $2D$ of $q_x(Y)$. If $V$ is the perpendicular from $x$ to this contact, then
```math
       2r_X m\cdot V=D^2,\qquad 2r_Y m'\cdot V\le4D^2.
```
Subtracting and using $|V|\le h_X$ gives $`d_X^2\le16r_X h_X\Delta`$, contradicting (2). Interchange the marks for the other radius order. [Lower estimate](Voronoi/ShortPairs/Lower.lean) · [Comparison](Voronoi/Soft/Place.lean)

**The top.** For a repeated long pair, the [spatial selection](Voronoi/Soft/Blocks.lean) lets us take a common origin and one endpoint $x$ for which the foot at every selected mark has norm at most $\eta$ times the **smallest** selected diameter. The selection pays separately for pairs moving away from the origin. If $x$ is isolated or the width test applies, we use the previous argument. The extra bit for the test can be kept constant by the same bounded selection of rows as for the direction boxes.

Write $v_X=X/|X|$ for the view from the origin, $`\beta_X=d_X/|X|`$ and $`\mu_X=d_X^2/|X|`$. The [estimates for the top](Voronoi/Soft/View.lean) give $`|v_X-m|\le2\beta_X`$ and $|X|\le2r_X$. Choose $X$ to have the smaller **diameter**, regardless of the order of the radii. The foot moves by at most $2\eta d_X$. Thus (2) with $`H_X=M h_X`$ gives
```math
 \begin{aligned}
       H_X\Delta &\le (2\mu_X+2\mu_Y)/10^4,\\
       |v_X-v_Y| &\le 2\beta_X+2\beta_Y+(\mu_X+\mu_Y)/H_X .
 \end{aligned}
```
The diameter order is what allows us to replace $`d_X^2/r_Y`$ by $2\mu_Y$.

The length $H_X$ lies between zero and $d_X$. As before it dominates the required multiples of $`\sigma_{xy}d_X`$ and of the distance between the projections of the origin on $x,y$. This follows from their respective bounds $`8h_X,17h_X`$ and our choice of $M$. Therefore the last display supplies the full turn bound needed in both [long chord comparisons](Voronoi/Chords/Escapes.lean). The previously required terms involving $H_Y$ or $H_X/|Y|$ can simply be added. [Direct bound](Voronoi/Opposite/Direct.lean) · [Use in the count](Voronoi/Opposite/Top.lean) · [Selection](Voronoi/Chords/LongArms.lean)

## 5. The bottom of a path

Fix a short pair $x,y$. Call a mark a return if the projection on $x$ is within $L/100$ of a fixed point. We state a slightly more general result because the two terms in its hypothesis enter for different reasons.

**Five returns lemma.** Assume consistent orientations as in Section 3, a cap of diameter one for the normals on $x$, and $\alpha\le1/100$. Suppose $L\le10^{-9} d$ at each return and
```math
                  10^{12}\alpha L^2\le d\max(F,\sigma L),
             \qquad F=w_{xy}.                                   \qquad\text{(3)}
```
Five returns with successive lengths increasing by factors of at least $10^{12}$ are impossible.

In our application, either test from Section 3 implies (3). For the first use $\alpha L\le 2A F$ and for the second use $\alpha\le K\sigma$, in both cases taking $\eta$ sufficiently small. The bound also holds with the other endpoint pinned. [Translation to (3)](Voronoi/Soft/Tests.lean)

**Proof.** Write $I,J$ for two returns in increasing order and put
```math
          b_I=L_I/r_I,\qquad m_I=m_x(I),\qquad \delta=|m_I-m_J|.
```
The foot on $x$ moves by at most $L_J/50$. Therefore $Q=q_y(I)$ is within $L_J/20$ of $q_x(J)$ and at least $9L_J/10$ from $q_y(J)$. The vector $V$ from $x$ perpendicularly to $Q$ has length $F_I$. At $I$ we have $m_I\cdot V\ge0$. At $J$ the Pythagorean identity for the projection on $y$ gives
```math
    2r_J m_J\cdot V = |Q-q_x(J)|^2-|Q-q_y(J)|^2\le-L_J^2/2.
```
Hence, using the planar estimate of Section 2 for the second inequality,
```math
            L_J b_J\le 4 F_I\delta,\qquad
            \sigma\delta\le16(b_I+b_J).                          \qquad\text{(4)}
```
[Sign change](Voronoi/ShortPairs/Return.lean) · [Two returns](Voronoi/Opposite/Jump.lean)

**The later return rules out small $F_I$.** Suppose $`F_I\le10^8\sigma L_I`$. The length gap gives $`10^4 F_I\le \sigma L_J`$. Then (4) gives $`b_J\le b_I`$, $`r_J\ge1000r_I`$ and $\sigma\delta\le32b_I$.

We would like to compare a distant contact at $I$ against the ball at $J$ as in Section 4. The foot on $x$ may now move **farther than the diameter** at $I$. But the first inequality of (4) pays for this extra distance,
```math
                       L_J^2/r_J\le4h_I\delta.
```
Indeed choose a contact at $I$ at distance $D\ge d_I/2$ from $q_x(I)$. It is within $`d_I+L_J`$ of $q_x(J)$. Its perpendicular from $x$ has length at most $h_I$. Subtract the two tests to obtain
```math
 \begin{aligned}
        d_I^2/(4r_I)&\le D^2/r_I\\
          &\le 2h_I\delta+2(d_I^2+L_J^2)/r_J\\
          &\le 10h_I\delta+d_I^2/(500r_I).
 \end{aligned}
```
Consequently $`d_I^2\le64 r_I h_I\delta`$. Together with $\sigma\delta\le32b_I$ this forces $`\sigma d_I\le2048\alpha_I L_I`$. Yet (3) and the assumed upper bound on $F_I$ give $`10^4\alpha_I L_I\le\sigma d_I`$. This contradiction proves that every return with a successor has $`F_I>10^8\sigma L_I`$. [Displacement cost](Voronoi/Opposite/Pay.lean) · [Contradiction](Voronoi/Opposite/Light.lean)

**Finish with the first four returns.** We now know that their widths are stable on the scale of their own chords. Moreover, putting $`E_I=d_I/(10^6 L_I)\ge1`$, condition (3) gives
```math
            10^8\sigma L_I\le F_I,\qquad h_I\le E_I^2 F_I,\qquad
            10^6 E_I L_I=d_I .
```
These are exactly the local hypotheses used in [the four returns proof](SHORTCHORDS.md#5-the-bottom-of-a-path), with the constant in [the formal lemma](Voronoi/ShortPairs/Four.lean) taken to be one. The fifth return was only needed to obtain the first inequality for the fourth return. [Reduction](Voronoi/Opposite/Promote.lean) · [Five returns](Voronoi/Opposite/Bottom.lean)

This proves the third fact and completes the [count](Voronoi/Soft/Count.lean).

## 6. The remaining range for triples

At a shortest chord, set $t=L/d$, $w=W/h$ and $s=\sigma/\alpha$. The three tests cover $t$ bounded below, $w$ at least a constant times $\max(t,s)$, or $s$ bounded below. Thus a family defeating all fixed choices of constants would need to explore the regime
```math
                 t\to0,\qquad s\to0,\qquad
                 w/\max(t,s)\to0 .
```
The five returns lemma by itself goes farther. It uses a comparison on the scale of $t^2$ in place of $t$. The need to control the turn over a displacement comparable to $d$ is a separate issue at shared cells and at the top.

[Lean theorem](Voronoi/Opposite.lean) · [Expanded Mathlib statement and axiom checks](VerifyOpposite.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
