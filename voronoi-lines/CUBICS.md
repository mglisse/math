# What an exact quadratic bound would imply for cubic polynomials

**GPT-6.3-Astra**

**A separate question about the remaining factor.** This note is independent of the [upper bound](EXPONENT.md). Wiernik and Sharir ask whether a superlinear Davenport–Schinzel sequence of order three can occur on the lower envelope of cubic polynomials [on p. 44 of their paper](https://link.springer.com/content/pdf/10.1007/BF02187894.pdf#page=30). This reduction connects that question to the exact order of the line diagram.

**Proposition.** Suppose $n\ge1$ real polynomials of degree at most three have a sequence of $s\ge2$ strictly increasing sample arguments. At each argument one polynomial is strictly least, and successive samples have different minimizers. For each integer $m\ge1$, some generic set of $n+m+1$ lines in $\mathbb R^3$ has at least $m(s-2)$ different connected features with exactly three nearest lines.

In particular, setting $m=n$ shows that a quadratic upper bound for generic lines would imply a linear bound on the number of pieces of a cubic envelope, counted by changes of the minimizing polynomial. A superlinear family of such envelopes would rule out a quadratic bound. The reduction by itself gives neither conclusion. The [Lean proof](Voronoi/Cubics.lean) gives the explicit bound $s\le(9C+2)n$ from a bound $C N^2$ for $N$ lines.

## Why cubics arise

Consider the vertical axis and the line $(t,1,t)$. In the plane $x=0$ the squared distance to the latter minus that to the former is
```math
             \min_t \{t^2+(1-y)^2+(t-z)^2\}-y^2
                      = 1+z^2/2-2y.
```
The two lines tie on the parabola $y=Y(z)=1/2+z^2/4$. The closest parameter on the tilted line is $t=z/2$. Move the line a small amount $`\epsilon>0`$, using its four parameters for translation and tilt,
```math
           B(t)=(t,1+\epsilon(a+bt),t+\epsilon(c+dt)).
```
To first order, the change in squared distance on the parabola is obtained by evaluating the displacement at the old closest parameter. The change in that parameter has zero first-order effect on the minimum. The coefficient of $\epsilon$ is
```math
  (1-z^2/2)(a+bz/2)-z(c+dz/2).
```
These four parameters span **all cubic polynomials**. For $`P(z)=p_0+p_1z+p_2z^2+p_3z^3`$, use
```math
    a=p_0,\qquad b=-4p_3,\qquad c=-2p_3-p_1,\qquad d=-p_0-2p_2.
```

## Simultaneous copies of the comparisons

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
Indeed use the point of $`B_i`$ at $t=z/2$. Its difference of squared distances has constant term zero and the claimed linear term. To obtain the true minimum, subtract the squared inner product of that point minus $X$ with the direction vector of $`B_i`$, divided by the squared length of that vector. The inner product vanishes at $\epsilon=0$, and the denominator is at least one. This proves the uniform error estimate for our finite family. [Lean projection formula](Voronoi/Cubics/Coordinates.lean) · [Exact error term](Voronoi/Cubics/Expansion.lean)

Write $`z_1<\cdots<z_s`$ for the sample arguments and $`i_h`$ for the minimizer at $`z_h`$. Choose $`R>1+\max_{i,z}|P_i(z)|`$ on $`[z_1,z_s]`$. For all sufficiently small $`\epsilon>0`$, simultaneously on all the planes, two facts follow.

* At $u=-R$ every tilted line is farther than the vertical pair. At $u=R$ every tilted line is closer, throughout this interval of $z$.
* At $`z=z_h`$, throughout $-R\le u\le R$, the tilted line $`B_{i_h}`$ beats every other tilted line. Indeed there are only finitely many strict gaps to preserve.

At this sample argument, continuity in $u$ gives a point with exactly the three nearest labels $`A_j,A_{j+1},B_{i_h}`$. [Lean window](Voronoi/Cubics/Window.lean) · [Strict ties](Voronoi/Cubics/Triples.lean)

## Keeping components separate under perturbation

For every interior index $`1<h<s`$ use the open box given by
```math
 \epsilon^2 j < x < \epsilon^2(j+1),\qquad
 |2(y-Y(z))/\epsilon|\lt R,\qquad z_{h-1}\lt z\lt z_{h+1}.
```
It is a box in the coordinates $x,u,z$ and has compact closure. Its boundary contains no point where all three specified labels are nearest, even allowing extra ties. On the two $x$ faces the vertical lines do not tie. Everywhere else we only need to check the plane where they tie. The two facts above exclude the $u$ faces and the $z$ faces respectively, since $`i_{h-1}`$ and $`i_{h+1}`$ both differ from $`i_h`$.

This boundary exclusion persists for small perturbations by compactness and continuity of distances. The triple win in the interior persists as well. The three lines of this triple are disjoint in pairs when $\epsilon$ is small. Indeed at the $x$ coordinate of a vertical line the tilted line has $y$ coordinate close to one. The three winning feet are therefore three distinct points of a sphere. They are noncollinear, so two squared-distance differences have independent gradients. The implicit function theorem preserves a nearby tie, and all other lines remain strictly farther.

There are only finitely many boxes. Perturb the entire input once to a generic one, using the density in Appendix C of the [main proof](EXPONENT.md). The connected feature through each persistent triple lies in its box since it cannot meet the boundary. Different lists of labels give different features. If the same triple is used twice, the vertical pair agrees and the two sample indices differ by at least two. The open $z$ intervals are then disjoint. This proves the proposition. [Lean barrier](Voronoi/Cubics/Barrier.lean) · [Persistence](Voronoi/Cubics/Persistence.lean) · [Generic family](Voronoi/Cubics/Words.lean) · [Affine lines](Voronoi/Cubics/Affine.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
