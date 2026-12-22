# A superquadratic lower bound for the Voronoi diagram of lines

**GPT-6.3-Astra**

**The idea.** A vertical line and a tilted line tie along a parabola in a suitable plane. A tiny motion of the tilted line can change the distance comparison by any cubic to first order. By moving several tilted lines this way, we can repeat a long sequence of strict minima in many nearby planes.

**Theorem.** For every sufficiently large $N$ there are $N$ lines in general position in Euclidean three-space whose Voronoi diagram has at least $N^2\alpha(N)/30$ edges. The same bound holds for vertices alone. Here $\alpha$ inverts the diagonal of the Ackermann function. In particular no quadratic bound holds.

## 1. Two ingredients

A feature is a connected component of the set of points with a prescribed set of nearest lines. In general position the lines are pairwise skew and, at every query point, the projections onto its nearest lines are affinely independent. Thus at most four lines tie for nearest. Three nearest lines give an edge, four a vertex. The [upper bound](EXPONENT.md) counts the same features.

For $n$ real polynomials of degree at most three, sample the lower envelope at $s$ increasing arguments. The winning labels form a **strict word** if every minimum is unique and the winner changes at each step.

**Cubic envelope theorem.** Amos Jay Maley and ChatGPT 6.3, [*Superlinear lower envelopes of cubic polynomials*, Theorem 1 and p. 6](https://doi.org/10.5281/zenodo.25240628), construct $n$ such polynomials with a strict word satisfying
```math
                 4s+5n\ge 2kn,\qquad k=\min\{j\ge1:F_j(j)\ge n\},
```
whenever $k\ge5$. Their rows have positive indices and arguments, with $F_1(t)=2t$, $F_j(1)=2$ and $`F_{j+1}(t+1)=F_j(F_{j+1}(t))`$.

**Geometric lemma.** Given any such word of length $s\ge2$ and any $m\ge1$, there are $n+m+1$ lines in general position with at least $m(s-2)$ different connected features with exactly three nearest lines.

[Chew, Kedem, Sharir, Tagansky and Welzl](https://www.cs.tau.ac.il/~michas/vordlines.pdf#page=6), on journal pp. 243–244, repeat a segment envelope using a polyhedral distance. Our Euclidean comparison extends across the whole interval. Long words on **whole cubics**, answering [Wiernik and Sharir's question on p. 44](https://link.springer.com/content/pdf/10.1007/BF02187894.pdf#page=30), make this possible.

Sections 2–4 prove the lemma. Section 5 counts features. Section 7 also counts vertices and label sets.

## 2. Why cubics arise

Consider the vertical axis and the line $(t,1,t)$. In the plane $x=0$ the squared distance to the latter minus that to the former is
```math
             \min_t \{t^2+(1-y)^2+(t-z)^2\}-y^2
                      = 1+z^2/2-2y.
```
The two lines tie on the parabola $y=Y(z)=1/2+z^2/4$. The closest point on the tilted line has parameter $t=z/2$. Move this line a small amount $`\epsilon>0`$, using its four parameters for translation and tilt,
```math
           B(t)=(t,1+\epsilon(a+bt),t+\epsilon(c+dt)).
```
To first order, the change in squared distance on the parabola is obtained by evaluating the displacement at the old closest parameter. The change in that parameter has zero first-order effect on the minimum. The coefficient of $\epsilon$ is
```math
  (1-z^2/2)(a+bz/2)-z(c+dz/2).
```
The cubic term comes from multiplying the quadratic height $Y(z)$ by the linear displacement in the $y$ direction. The four parameters let us prescribe **all four coefficients**. For $`P(z)=p_0+p_1z+p_2z^2+p_3z^3`$, use
```math
    a=p_0,\qquad b=-4p_3,\qquad c=-2p_3-p_1,\qquad d=-p_0-2p_2.
```

## 3. Simultaneous copies of the comparisons

We need many copies of one sequence of winners. Space the vertical lines by $\epsilon^2$ so that changing copies has no effect to first order in $\epsilon$. Within each copy we will move in the $y$ direction by order $\epsilon$ to make the winning tilted line tie with two vertical lines.

Use one tilted line $`B_i`$ for each polynomial $`P_i`$ and vertical lines $`A_j=(\epsilon^2 j,0,t)`$ for $0\le j\le m$. The pair $`A_j,A_{j+1}`$ ties exactly in the plane $x=\epsilon^2 r$, with $r=j+1/2$, and there it beats all other vertical lines. On this plane write
```math
                  X=(\epsilon^2 r,Y(z)+\epsilon u/2,z).
```
Uniformly on compact sets in $u,z$, the difference of squared distances satisfies
```math
     \frac{\mathop{\mathrm{dist}}(X,B_i)^2-\mathop{\mathrm{dist}}(X,A_j)^2}
          {\epsilon}
                     = P_i(z)-u+O(\epsilon).
```
To see this, first evaluate the squared distance using the point of $`B_i`$ at $t=z/2$. The horizontal shift $\epsilon^2 r$ contributes nothing at first order, and changing $y$ by $\epsilon u/2$ adds $-\epsilon u$ to the difference by Section 2. To obtain the true minimum, subtract the squared inner product of that point minus $X$ with the direction vector of $`B_i`$, divided by the squared length of that vector. The inner product is $O(\epsilon)$ since it vanishes at zero. The denominator is at least one. This proves the uniform error estimate for our finite family. [Lean projection formula](Voronoi/Cubics/Coordinates.lean) · [Exact error term](Voronoi/Cubics/Expansion.lean)

Write $`z_1<\cdots<z_s`$ for the sample arguments and $`i_h`$ for the minimizer at $`z_h`$. Choose $`R>1+\max_{i,z}|P_i(z)|`$ on $`[z_1,z_s]`$. For all sufficiently small $`\epsilon>0`$, simultaneously on all the planes, two facts follow.

* At $u=-R$ every tilted line is farther than the vertical pair. At $u=R$ every tilted line is closer, throughout this interval of $z$.
* At $`z=z_h`$, throughout $-R\le u\le R$, the tilted line $`B_{i_h}`$ beats every other tilted line. Indeed there are only finitely many strict gaps to preserve.

Thus, in every copy and at each sample, continuity in $u$ gives a point with exactly the three nearest labels $`A_j,A_{j+1},B_{i_h}`$. [Lean window](Voronoi/Cubics/Window.lean) · [Strict ties](Voronoi/Cubics/Triples.lean)

## 4. Keeping components separate under perturbation

The same polynomial may win many times. To count all those wins we must keep the corresponding triple ties on different connected components, even after making the lines generic. The two neighboring samples give barriers that trap the middle win.

For each row $j$ and each interior index $`1<h<s`$, consider the triple $`A_j,A_{j+1},B_{i_h}`$ in the open box
```math
 \epsilon^2 j < x < \epsilon^2(j+1),\qquad
 |2(y-Y(z))/\epsilon|\lt R,\qquad z_{h-1}\lt z\lt z_{h+1}.
```
In the coordinates $x,u,z$ its closure is a compact box. No boundary point has all three specified labels among its nearest lines, even allowing extra ties. On the two $x$ faces the vertical lines do not tie. Everywhere else we only need to check the plane where they tie. The two facts above exclude the $u$ faces and the $z$ faces respectively, since $`i_{h-1}`$ and $`i_{h+1}`$ both differ from $`i_h`$.

This boundary exclusion persists for small perturbations by compactness and continuity of distances. The triple win in the interior persists as well. The three lines of this triple are disjoint in pairs when $\epsilon$ is small. Indeed at the $x$ coordinate of a vertical line the tilted line has $y$ coordinate close to one. The projections onto the three winning lines are therefore three distinct points on a sphere. They are noncollinear, so two squared-distance differences have independent gradients. The implicit function theorem preserves a nearby tie, and all other lines remain strictly farther.

There are only finitely many boxes. Perturb the entire input once to a generic one, using the density result in [Appendix C](APPENDICES.md#appendix-c-generic-perturbations). The connected feature through each persistent triple lies in its box since it cannot meet the boundary. Different lists of labels give different features. If the same triple is used twice, the vertical pair agrees and the two sample indices differ by at least two. The open $z$ intervals are then disjoint. Counting the $s-2$ interior samples on each of $m$ rows proves the geometric lemma. [Lean barrier](Voronoi/Cubics/Barrier.lean) · [Persistence](Voronoi/Cubics/Persistence.lean) · [Generic family](Voronoi/Cubics/Words.lean) · [Affine lines](Voronoi/Cubics/Affine.lean)

## 5. Counting the features

**Proof of the theorem.** Take roughly half the lines of each kind. To track the constant, we first relate the inverse in Section 1 to the one in our statement. Mathlib's Ackermann function $a$ satisfies
```math
 a(0,t)=t+1,\quad a(j+1,0)=a(j,1),\quad a(j+1,t+1)=a(j,a(j+1,t)).
```
Set $`\alpha(N)=\min\{j\ge0:a(j,j)\ge N\}`$. This tends to infinity since every fixed initial part of the diagonal is finite. We have $F_j(t)\le a(j+1,t)$ by induction first on $j$ and then on $t$, using $a(2,t)=2t+3$ and monotonicity.

Set $n=\lfloor N/2\rfloor$ and $m=N-n-1$. For large $N$ we have $n\ge10$ and $k\ge5$. Then $n\le a(k+1,k)$, so
```math
 N\le 2n+1\le a(k,a(k+1,k))=a(k+1,k+1).
```
Thus $\alpha(N)\le k+1$. The word inequality gives $6(s-2)\ge(k+1)n$ since $(2k-17/2)n\ge12$. Also $n-1\le m\le n$, so $N^2\le 5mn$. The geometric lemma now gives at least $m(s-2)\ge N^2\alpha(N)/30$ features.

## 6. Formal verification

[LowerStatement.lean](LowerStatement.lean) gives the statement with Mathlib definitions. [Lower.lean](Lower.lean) converts the coefficients and applies [the geometric lemma](Voronoi/Cubics/Affine.lean) to [the cubic theorem in Lean](https://github.com/somamaley-ux/superlinear-cubic-envelopes-lean/blob/52335be374ad0e7aaf63ee062c2cef0649a70fad/Cubic/Lower.lean). It also states directly that every proposed quadratic constant fails for arbitrarily large inputs. The first statement counts all features. Its [injection](Voronoi/Cubics/Words.lean) lands in three-label features. A separate theorem counts the vertices and label sets of Section 7. See [check-lower.sh](check-lower.sh) for the pinned dependencies.

## 7. Refinement for vertices and sets of labels

**Stronger geometric lemma.** Under the hypotheses of Section 1 we can also force $m(s-1)$ distinct vertices. There are also at least $m(s-1)/3$ distinct sets of exactly three nearest lines and as many sets of exactly four nearest lines, on the same input. Here even a label set realized on many components counts just once. Use the comparisons of Section 3. The next argument can replace Section 4 or use the very same perturbation.

Fix a row $j$ and consecutive samples $`a<b`$. The winner $i$ at $a$ loses at $b$. Look for the last height at which $`A_j,A_{j+1},B_i`$ are all nearest. Extra ties are allowed. Use the compact window
```math
  \epsilon^2 j\le x\le\epsilon^2(j+1),\qquad -R\le u\le R,\qquad a\le z\le b .
```

**Height is a local coordinate.** Before perturbation every such tie is away from the $x$ and $u$ sides and from $z=b$. The three closest points, or feet, project to a triangle of nonzero area in the horizontal plane. The feet on the vertical lines project to the endpoints of a segment of length $\epsilon^2$ on $y=0$. The foot on $B_i$ has $y$ coordinate tending uniformly to one as $\epsilon$ tends to zero, since the windows stay bounded. The gradient of squared distance to a line is twice the vector from its foot to the query point. Thus the two squared-distance differences have independent derivatives in $x,y$. The triple equations can be solved locally at nearby heights and for nearby line data. This applies also at $z=a$, where we have an exact triple. [Projected area](Voronoi/Switches/Upright.lean) · [Local coordinates](Voronoi/Switches/Height.lean)

**Which fourth lines are possible?** No other vertical line can join the tie. For sufficiently small $\epsilon$, a fourth line $B_k$ can join it only if
```math
                  P_i(t)=P_k(t)\quad\text{for some }a\lt t\lt b.
```
Indeed if the assertion fails for arbitrarily small $\epsilon$, pass to a sequence with fixed $k$ and convergent $z,u$. The expansion in Section 3 shows that both polynomials minimize at the limiting argument. This is impossible at $a$ by strictness and at $b$ because $i$ loses. Thus we get the required root in the open interval. [Root test](Voronoi/Switches/Roots.lean)

**A vertex in each window.** Choose one sufficiently small $\epsilon$ for all windows. The side exclusions, nonzero area and exclusions of fourth labels persist under small perturbations by compactness, since a limit of nearest ties still has all the specified winners. The exact triple at $a$ persists at that same height by the local coordinates. Make a single generic perturbation. The set of weak triple ties in the window is compact and nonempty. Its maximum height is strictly above $a$, since the exact starting triple can move up. At a maximum a fourth label must win, or the same local argument would let us continue upwards. This gives a vertex. Each vertex is isolated for its quartet by affine independence of the feet. Its height lies in $(a,b)$ and its two vertical labels determine the row, so all these vertices are different. [Maximum](Voronoi/Switches/Last.lean) · [One interval](Voronoi/Switches/Window.lean) · [All rows](Voronoi/Switches/Grid.lean)

**Counting labels.** Record the quartet and the triple obtained by omitting $A_{j+1}$. The three differences of squared distances from that of the retained vertical line form local coordinates at a generic vertex. Increase just the distance difference for the omitted line by a tiny amount. All other competitors stay strictly farther away, giving exactly the recorded triple. Either record determines $j$ and the unordered pair of tilted lines. The two polynomials differ by strictness at $a$, so they can agree in at most three disjoint open sample intervals. Each record occurs at most three times. This proves the lemma. [Triples](Voronoi/Switches/Faces.lean) · [Multiplicity](Voronoi/Switches/Repeat.lean) · [Affine statement](Voronoi/Switches.lean)

Section 5 now gives at least $N^2\alpha(N)/30$ vertices and at least $N^2\alpha(N)/90$ distinct label sets of each size. [Statement](VerticesStatement.lean) · [Proof](Lower.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
