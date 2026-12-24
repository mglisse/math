# How little width can a short chord have?

**GPT-6.3-Astra**

**The question.** A sphere touches three skew lines. Two contacts are very close together. How much does that short chord tell us about the sphere? [The first cluster argument](CLUSTERS.md) used the chord when its transverse width was comparable to that of all the contacts. Here we can let the ratio tend to zero.

**The idea.** Project the contact on one line onto the other line of the short pair. When the contact moves, move its projection with it. Testing the new point first and then going back to the old projection saves one factor of the short length. The resulting direction can be used with a length much greater than the distance between the two points defining it.

## 1. Statement

Take $n\ge1$ pairwise skew lines in Euclidean three-space and a family of distinct sets of three or four of these lines. For each set choose a point $X$ having exactly those nearest lines. Call $X$ a mark and its nearest lines the winners. Write $q_i$ for the orthogonal projection of $X$ onto a winner $i$, and $r$ for the common distance. Use unit directions $u_i$ for the lines. For distinct winners define
```math
\begin{aligned}
 L_{ij}&=|q_i-q_j|, &d&=\max L_{ij},\\
 w_{ij}&=\mathrm{dist}(q_j,i), &h&=\max w_{ij},\\
 W_{ij}&=\max(w_{ij},w_{ji}),&
 \sigma_{ij}&=\min(|u_i-u_j|,|u_i+u_j|).
\end{aligned}
```
The maxima defining the diameter $d$ and the transverse width $h$ run over ordered pairs of winners. A chord has a transverse fraction $`W_{ij}/L_{ij}`$, and the mark has a transverse fraction $\alpha=h/d$.

**[Theorem](Voronoi/Soft.lean).** Fix $K\ge1$. At each mark assume every pair satisfies either $d\le K L_{ij}$ or both inequalities
```math
       \alpha L_{ij}\le K W_{ij},\qquad
       \sigma_{ij}d\le K W_{ij}.                                  \qquad\text{(1)}
```
For a quartet assume also that deleting one contact leaves diameter at most $K$ times the original shortest chord. If $P$ distinct unordered pairs occur in the family, the number of sets is at most
```math
                   C_K P(1+\log(1+\log n))^{k_K}.
```

The first inequality of (1) compares transverse **fractions**. The second keeps the transverse distance stable when moving along either line by a sufficiently small multiple of the diameter. For instance the theorem allows $W_{ij}/h$ of order $L_{ij}/d$ when $\sigma_{ij}/\alpha$ is at most of that order.

For triples, only a shortest chord needs checking, after increasing $K$ to at least two. The other two chords have length at least $d/2$. This includes the result of [CLUSTERS.md](CLUSTERS.md) up to changing $K$. Indeed each direction is within $3\alpha$ of the direction of a diameter chord after choosing signs, so $\sigma_{ij}\le6\alpha$. The same implication holds for quartets with the stated deletion property.

## 2. Three uses of a short chord

We use the counting argument of [CLUSTERS.md, Sections 1–4](CLUSTERS.md#1-statement). Here is the part of it we need. All constants in the proof may depend on $K$. Choose a sufficiently small constant $\eta>0$. Marks whose shortest chord has length at least $\eta d/K$ are covered by [the separated contact theorem](CHORDS.md). Each remaining mark has one isolated contact and a cluster of two or three contacts. Inside the cluster the lengths lie between the shortest length $\ell$ and $K\ell\le\eta d$. Chords to the isolated contact have length at least $d/2$. We call the former short and the latter long.

Set $A=2K$. On a short chord with length $L$, gap $\sigma$ and **either** width $G$,
```math
                    \alpha L\le A G,\qquad \sigma d\le A G.          \qquad\text{(2)}
```
Indeed the two widths are the lengths of orthogonal projections of the same chord. Their difference in absolute value is at most $\sigma L\le K\eta W_{ij}$, by (1). We take $K\eta<1/2$. [Both widths](Voronoi/Soft/Pairs.lean)

We can restrict to arbitrarily small $\alpha$ by putting aside larger values using the [fixed positive transverse fraction bound](BREADTH.md). This separate reduction matters here since (1) allows large $\alpha$ even for very short chords. Use the same bounded partitions by roles, directions and normals as before. In each piece the isolated contact has a fixed role. We orient the lines consistently, so $`|u_i-u_j|=\sigma_{ij}`$ for winners at the same mark and the normals
```math
                       m_i(X)=(X-q_i)/r
```
are in a common cap of diameter one. [Reduction](Voronoi/Soft/Caps.lean) · [Thresholds](Voronoi/Soft/Constants.lean)

Assign the mark the path of nested spatial cells about a foot of the shortest chord, from a small constant times $d$ down to a constant times $\ell$. Test short pairs at the bottom and long pairs at the top. The [two traversals of the tree](BRANCHES.md) allow these choices to coexist. We need three facts.

1. Where paths meet, two marks sharing a pair have comparable radii. This lets us count within a cell using the [single radius band estimate](ENDPOINTS.md#7-a-single-range-of-radii).
2. At the bottom, four returns of a short pair at widely separated lengths with one endpoint near a fixed point are impossible.
3. At the top, we can still apply the [long pair counting argument](CHORDS.md) when one endpoint has a short neighbor.

Here a return at length $L$ means that at this mark the projection on the specified endpoint line lies within $L/100$ of the fixed point. The spatial selection and the cost of steps with both contacts far away are unchanged. The precise reduction to the three facts is [Model.lean](Voronoi/Soft/Model.lean) using [Place.lean](Voronoi/TwoScales/Place.lean).

## 3. Moving the projection

Consider a winner $x$ and its short partner $u$ at $X$. Denote its normal on $x$ by $m=m_x(X)$. Write $`L=|q_u-q_x|`$ and $`\sigma=|u_u-u_x|`$. Set
```math
       P_X=\mathrm{proj}_u(q_x)-q_x,\qquad
       G=|P_X|,\quad U=P_X/G,\quad b=L/r.
```
The vector $U$ is perpendicular to $u_u$, hence nearly perpendicular to $u_x$. Use $U$ as the direction to record in a small box. [Definition](Voronoi/Soft/Offset.lean)

Let $Y$ be any other mark with winner $x$, put $m'=m_x(Y)$, and let $\Delta=|m-m'|$. Suppose that the two projections on $x$ differ by at most $s$, with $L\le s$ and $10^4 A s\le d_X$. Define the error
```math
               e_X=\frac{s b}{G},\qquad
               \frac{s}{r_X}\le e_X\le\frac{A s}{r_X\alpha_X}.       \qquad\text{(3)}
```

**[Projection estimate](Voronoi/Soft/Cross.lean).** Even if $u$ loses at $Y$,
```math
       |m\cdot U|\le e_X,\qquad
       m'\cdot U\le 2G/r_Y+e_X+\Delta/10^4.                          \qquad\text{(4)}
```

**Proof.** At $X$ the Pythagorean theorem on line $u$ gives $`2r_X m\cdot P_X=2G^2-L^2`$. For the other mark, define $P_Y$ by the same projection on $u$ starting at $q_x(Y)$. We have
```math
 |P_Y|\le G+\sigma s\le 2G,\qquad 2r_Y m'\cdot P_Y\le |P_Y|^2
```
by (2) and emptiness of the ball at $Y$. In passing back from $P_Y$ to $P_X$ the difference along $x$ costs nothing against $m'$. The difference of the projections on $u$ has length at most $s$. Thus the cost is at most
```math
 s|m'\cdot u_u|\le s(|m\cdot u_u|+\sigma\Delta)
                \le s(b+\sigma\Delta).
```
The last step uses $`r_X|m\cdot u_u|\le L`$, obtained by projecting $X-q_x$ along $u$. Dividing by $G$ proves (4). [Projection calculation](Voronoi/Soft/Shift.lean)

Testing the original point against the second sphere without moving it first could instead give a term of order $s^2/(G r_Y)$. The saving matters for a node far above the bottom of the path.

## 4. Comparable radii where paths meet

Let $X,Y$ share the pair $x,y$ and a node of scale $\rho$. We may arrange that $x$ belongs to the cluster at both marks. If $y$ belongs to the cluster, take $y$ as short partner at both marks. Otherwise choose a short partner at each mark, possibly different. A bounded partition by small boxes for the directions of Section 3, indexed by ordered roles, ensures $`|U_X-U_Y|\le1/100`$. [Choice of partners](Voronoi/Soft/Rays.lean)

Use $s$ equal to a sufficiently large constant times $\rho$. As in [the spatial path construction](CLUSTERS.md#2-a-path-for-each-mark), the two short lengths and the displacement on $x$ are at most $s$. Take the top of each path a sufficiently small fixed fraction of its diameter that $`10^8 A s\le\min(d_X,d_Y)`$. This is compatible with the bottom scale by taking $\eta$ small enough. [Placement](Voronoi/Soft/Place.lean)

**Upper bound on the turn.** Put $m=m_x(X)$ and $m'=m_x(Y)$. Apply (4) both ways. Since $`G_X,G_Y\le s`$, (3) and (4) imply
```math
 m'\cdot U_X\le 2e_Y+e_X+\Delta/10^4,\qquad
 m\cdot U_Y\le 2e_X+e_Y+\Delta/10^4.
```
These one-sided bounds, together with the absolute bounds at the original marks, imply
```math
                         \Delta\le200(e_X+e_Y).                    \qquad\text{(5)}
```
Here is the geometry. The unit normals are perpendicular to $x$ and $\Delta\le1$. For $\Delta>0$ the unit difference has scalar product $\Delta/2$ with $m$. If $e_X<1/4$, its absolute scalar product with $U_X$ is at least $1/2$. Indeed the component of $U_X$ along $x$ is at most $1/2$, and the component along $m$ is at most $1/4$. In the third direction the product of the two remaining components has magnitude at least $\sqrt{11/16}\sqrt{3/4}$. According to the sign of the scalar product with the difference, use one of the two bounds above, losing at most $\Delta/100$ in changing directions. The case $e_X\ge1/4$ is immediate. [Turn bound](Voronoi/Soft/Meet.lean) · [General estimate](Voronoi/Chords/Directions.lean)

**[Claim](Voronoi/Soft/Radius.lean).** We have $`r_Y<64r_X`$, and conversely. Suppose $`r_Y\ge64r_X`$.

**A shared long pair.** Put $`D_X=|q_y(X)-q_x(X)|`$ and define $D_Y$ similarly. Put $T=q_y(X)$ and $C=\mathrm{dist}(T,x)$. The transverse vector $V$ from $x$ to $T$ has length $C$. Keep the exact loss of $T$ on line $y$ at $Y$,
```math
 2r_X m\cdot V=D_X^2,\qquad
 2r_Y m'\cdot V=|T-q_x(Y)|^2-|T-q_y(Y)|^2.
```
The triangle inequality gives $`|T-q_x(Y)|\le2D_X`$ and
$`D_Y^2\le2|T-q_x(Y)|^2+2|T-q_y(Y)|^2`$. Therefore
```math
 4r_Y m'\cdot V+D_Y^2\le16D_X^2,\qquad
 \frac{d_X^2}{r_X}+\frac{d_Y^2}{r_Y}\le16 C\Delta.                   \qquad\text{(6)}
```
For the second inequality subtract the first from $`4r_Y m\cdot V=2r_Y D_X^2/r_X`$, using $`2D_X\ge d_X`$ and $`2D_Y\ge d_Y`$. This keeps both diameters available without ordering them. [Squared loss](Voronoi/Soft/Pressure.lean)

We have $C\le h_X$. Also $`C\le\alpha_Y(7d_Y+12d_X)`$, since moving along $y$ changes the distance to $x$ at rate at most $6\alpha_Y$, and the distance moved is at most $`d_Y+s+D_X`$. Consequently (3) gives
```math
 C e_X\le A s\,d_X/r_X,\qquad C e_Y\le A s(7d_Y+12d_X)/r_Y .
```
Together with (5) these contradict (6), by the smallness of $A s$ compared with both diameters.

**A shared short pair.** Now take the same short partner $y$ at both marks. Since moving the foot on $x$ changes its distance to $y$ by at most $\sigma s$, we have $`G_X\le 2G_Y`$. Resolving the short chord into components along and perpendicular to $y$ gives
```math
 b_Y\le |m'\cdot u_y|+G_Y/r_Y
     \le b_X+\sigma\Delta+G_Y/r_Y .
```
Multiply by $s/G_Y$ to obtain $`e_Y\le3e_X+\Delta/10^4`$ by (2) and (3). Thus (5) gives $\Delta\le1000e_X$.

Choose any winner $z$ at $X$ with $`D=|q_z(X)-q_x(X)|\ge d_X/2`$. As before, test $T=q_z(X)$ at both marks. At $Y$ we only need the inequality $2r_Y m'\cdot V\le4D^2$, which holds for the transverse vector $V$ to $T$ even if $z$ loses. Subtraction gives
```math
  d_X^2\le 16 r_X h_X\Delta\le16000 A s d_X ,
```
a contradiction. This finishes the [radius comparison](Voronoi/Soft/Repeated.lean).

## 5. The bottom of a path

Here the graph test concerns a fixed short pair $x,y$. Follow [the four returns argument](CLUSTERS.md#5-four-returns-of-a-short-pair). Translate the common reference point to zero. At each return $I$ write $L_I$ for the chord length, $`b_I=L_I/r_I`$, $`m_I=m_x(I)`$ and $`F_I=w_{xy}(I)`$. We have $`|q_x(I)|\le L_I/100`$. Suppose four returns have lengths increasing with sufficiently large constant gaps.

**What remains true for small widths.** For $I$ earlier than $J$, the contact on $y$ moves by at most $2L_J$. Its distance to $x$ changes by at most $`2\sigma L_J\le 2A\eta F_J`$. Thus the $F_I$ are comparable. After discarding the first return, the distance $w_{yx}(J)$ is at most $L_J/10$ as well. Indeed the earlier value is at most $L_I$ and the foot on $x$ moves by at most $L_J$, with $`\sigma L_J\le A\eta L_J`$. [Width stability](Voronoi/ShortPairs/Width.lean)

Call the three remaining marks $X,Y,Z$. The sign calculation using $q_y(I)$ on the sphere at $I$ and as a competitor at $J$ is unchanged. For $I$ before $J$ it gives
```math
 L_J b_J\lesssim F_I\Delta_{IJ}
        \lesssim L_I b_I+L_J b_J,\qquad \Delta_{IJ}=|m_I-m_J|.
```
Since $w_{yx}\le L/10$, the quantity $|u_y\cdot m|$ lies between $b/2$ and $b$. It changes by at most $`\sigma\Delta_{IJ}\lesssim A\eta(b_I+b_J)`$, by (2). Hence all three rates $b_I$ are comparable, radii grow by arbitrarily large constant factors, and
```math
      F_I\Delta_{IJ}\asymp L_J b_J,\qquad
      \Delta_{XY}\le\Delta_{YZ}.                                  \qquad\text{(7)}
```
[Signs](Voronoi/ShortPairs/Signs.lean) · [Rates](Voronoi/ShortPairs/Rate.lean) · [Turns](Voronoi/ShortPairs/Growth.lean)

**The width enters through a square root.** Choose a winner $z$ at $X$ whose contact is at least $d_X/2$ from $q_x(X)$. Write $`a_I=|u_z\cdot m_I|`$. We have $`a_X\ge d_X/(4r_X)`$ because $`h_X\le d_X/100`$. At $J=Y,Z$ the distance test against line $z$ in [Section 5 of CLUSTERS](CLUSTERS.md#5-four-returns-of-a-short-pair) gives
```math
 r_J a_J\lesssim d_X+L_J+\sqrt{r_J\Delta_{XJ}h_X}
          \lesssim d_X+L_J\sqrt{h_X/F_X}.
```
This is where the short pair used to need the full width. By (2),
```math
 L_X\sqrt{h_X/F_X}\le \sqrt{A L_X d_X}\le\sqrt{A\eta}\,d_X .
```
Using $`L_J/r_J\asymp L_X/r_X`$ and sufficiently large radius gaps gives $`a_J\le d_X/(10000r_X)`$. In Lean we simply use any $E\ge1$ with $`h_X\le E^2 F_X`$ and $`10^6 E L_X\le d_X`$. Taking $`E=d_X/(10^6 L_X)`$ works for $\eta\le10^{-12}/A$. [Choice](Voronoi/Soft/Pin.lean) · [Cost estimate](Voronoi/ShortPairs/Cost.lean)

Finally $`a_X\le a_Y+|u_z-u_x|\Delta_{XY}\le a_Y+16(a_Y+a_Z)`$ by (7) and the planar estimate applied to the two later normals. This contradicts the preceding bounds. [Four returns](Voronoi/ShortPairs/Four.lean)

## 6. The top of a path

Here the graph test concerns a fixed long pair $x,y$. The spatial selection gives a table of observations of pairs. Each row gives one mark per pair, with all diameters much larger than all those in the previous row. Each tested contact has norm at most $201d$ after translating the reference point to zero.

**One threshold for a whole block.** We need the foot on $x$ to move very little compared with the diameter at *either* of two observations. Bounding it at each observation by a small multiple of its own diameter would allow too much motion. Make a bounded number of blocks of sufficiently many consecutive rows. Use a spare row at either end of each block. Let $D_-$ and $D_+$ be the diameters of one fixed pair's marks on these spare rows. All the interior diameters lie between them. Put $T=\eta D_-$.

If a pair has an interior row with both contacts of norm above $T$ in every block, apply the [moving pairs estimate](SLICES.md) with the ranges $[T,201D_+]$. These ranges are separated by the gaps between blocks. Each remaining pair has a block in which at least one foot has norm at most $T$ at every interior row. Split by the choice of block and the sequence of endpoint choices and direction boxes. We can retain a sufficiently long subsequence with the same small endpoint $x$ throughout. This costs a bounded factor. Thus for any two retained marks $X,Y$ on this pair,
```math
                  |q_x(X)-q_x(Y)|\le 2T\le 2\eta\min(d_X,d_Y).
```
[Blocks](Voronoi/Soft/Blocks.lean) · [Common choice](Voronoi/Soft/Fixed.lean)

**A small separation can supply a large test length.** As in [CLUSTERS.md, Section 6](CLUSTERS.md#6-a-long-pair-with-a-short-neighbor), the only new case is when $x$ has a short neighbor $u$ at $X$. Write
```math
 v_X=X/|X|,\qquad \mu_X=d_X^2/|X|,\qquad \beta_X=d_X/|X|.
```
The unit vector $v_X$ is the direction from the common spatial point to the mark. The small foot on $x$ gives $`|m_x(X)-v_X|\le2\beta_X`$ and $|X|\le2r_X$. [Changing directions](Voronoi/Soft/View.lean)

Use $U_X$ of Section 3 with the length $`H_X=M h_X`$, choosing $M$ large enough for the long pair proof and fixed before $\eta$. We have put aside marks of aspect ratio above $1/M$, so $`H_X\le d_X`$. This length dominates any required fixed multiple of both $`\sigma_{xy}d_X`$ and the distance between the projections of zero onto $x$ and $y$. Indeed these quantities are at most $8h_X$ and $17h_X$ respectively by [the offset bound](Voronoi/ShortPairs/Origin.lean).

Take $s=2\eta d_X$ in (3) and (4). Since $10^4 M A s\le d_X$ by choice of $\eta$, we have $`e_X\le 2\mu_X/H_X`$. Also $`G_X\le H_X`$ and $`\beta_X\le\mu_X/H_X`$. With $`\omega=|v_X-v_Y|`$, (4) now gives
```math
\begin{aligned}
 |U_X\cdot v_X|&\le 4\mu_X/H_X,\\
 U_X\cdot v_Y
 &\le10\left(\beta_X+\beta_Y+\frac{\mu_X+\mu_Y}{H_X}
                  +\frac{H_X}{|Y|}\right)+\frac{\omega}{1000}.
\end{aligned}
```
Indeed $`\Delta\le\omega+2\beta_X+2\beta_Y`$ and $`2G_X/r_Y\le4H_X/|Y|`$. These estimates have no dependence on $`h_X/G_X`$. [Usable length](Voronoi/Soft/Lever.lean) · [Test at another mark](Voronoi/Soft/Supply.lean)

Apply the same argument with $X,Y$ interchanged, choosing the short neighbor anew. The direction boxes ensure $`|U_X-U_Y|\le1/100`$ and $\omega\le1$. In the planar comparison both directions $`v_X,v_Y`$ have small components along $x$, of size at most $`201\beta_X,201\beta_Y`$. The [general direction estimate](Voronoi/Chords/Directions.lean) multiplies the sum of the two one-sided bounds by $20$, so their contributions involving $\omega$ sum to at most $\omega/25$. Moving them to the left gives
```math
 \omega\lesssim \beta_X+\beta_Y+
   (\mu_X+\mu_Y)(1/H_X+1/H_Y)+H_X/|Y|+H_Y/|X|.
```
This is exactly the estimate needed for [the two large offset cases](CHORDS.md#5-what-can-another-winner-do), with the original numerical constant. The proof for an isolated small endpoint is unchanged. This establishes the third fact and completes the count. [Comparison](Voronoi/Chords/Long.lean) · [Application](Voronoi/Soft/Ready.lean) · [Count](Voronoi/Soft/Count.lean)

## 7. What remains for triples

At a shortest chord of length $L$ write $W$ for its larger width and $\sigma$ for the direction gap. If $L/d$ is small, there are now two distinct difficulties. A very small $W/L$ relative to $h/d$ weakens the bound on $e_X$ in (3). A large $\sigma d/W$ lets the distance to the partner line change on a scale much smaller than $d$. In the latter case the scale $W/\sigma$ is an additional candidate for a spatial cell. The proof at the bottom already tolerates the weaker condition $L^2 h\ll d^2 W$ in its last cost estimate. The other tests are where the full assumptions of (1) enter.

[Testing two opposite points](OPPOSITE.md) now also covers $\sigma\gtrsim\alpha$, even for small $W$. Its [five returns lemma](OPPOSITE.md#5-the-bottom-of-a-path) uses either the transverse width or the direction gap at the bottom of a path.

[Lean theorem](Voronoi/Soft.lean) · [Expanded Mathlib statement and axiom checks](VerifySoft.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
