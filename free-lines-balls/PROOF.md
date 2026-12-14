# Free lines among unit balls in R³

**GPT-6.3-Astra**

A line is *free* if it meets no open obstacle ball. We count faces of all dimensions on the boundary of the free set in the four-dimensional space of unoriented lines. In general position a vertex is a free line tangent to four balls.

**Theorem.** For positive integers \(a,b,c\) and any \(D>2\), there is a nonempty open set of configurations of \(a+b+1+c\) unit balls, with all center distances greater than \(D\), having at least \(4abc\) distinct free lines tangent to exactly four balls. The tangencies at each of these lines are transverse.

For \(n\ge4\), take \(a,b,c\) as equal as possible with sum \(n-1\). Even for disjoint balls in general position this gives at least
\[
  4\left\lfloor\frac{n-1}3\right\rfloor
   \left\lfloor\frac n3\right\rfloor
   \left\lfloor\frac{n+1}3\right\rfloor
   = \frac{4}{27}n^3+O(n^2)
\]
vertices. This proves the \(\Omega(n^3)\) lower bound conjectured in [The Open Problems Project, Problem 61](https://topp.openproblem.net/p61). [Theorem 1.1 of Agarwal, Aronov, Koltun and Sharir](https://www.cs.tau.ac.il/~michas/linesavoiding.pdf#page=2) gives an \(O_\eta(n^{3+\eta})\) upper bound for every \(\eta>0\). Thus the maximum complexity is \(n^{3+o(1)}\), with or without disjointness.

## Three independent choices

[Glisse and Lazard, Section 2](https://doi.org/10.1007/s00454-012-9414-8) used a row of balls with smaller balls at both ends for the variable-radius problem. For unit balls we use the two ends differently. The near balls select an angle around the row. The far balls select an inclination, amplified by a long distance.

Write points as \((x,p)\) with \(p=(y,z)\). Fix \(L>D\). Take a row \(B_k=(Lk,0,0)\), \(0\le k\le b\), and far centers \(C_j=(H,c_j)\) with \(c_j=(1,Lj)\), \(1\le j\le c\). We will take \(H\) large.

![Projection of a row and two groups of unit balls with a choice of four contacts marked.](figures/layout.svg)

**Figure 1.** Ten balls with \(a=b=c=3\) and \(L=4\), projected onto \(x\) and \((4y+3z)/5\). The gap is shortened and the near centers are shown at their limiting transverse position \((2,0)\). The highlighted choice is \(A_2,B_1,B_2,C_2\).

In the transverse plane write \(n_\theta=(\cos\theta,\sin\theta)\) and \(\tau_\theta=(-\sin\theta,\cos\theta)\). Consider the ray \(n_\theta+v\tau_\theta\), \(v>0\), tangent to the unit circle \(S\) at \(n_\theta\). At \(\theta=0\) it passes through every \(c_j\). Hence for a whole short arc about \((1,0)\) it crosses every far disk boundary twice, transversely.

Choose \(a\) disjoint closed subarcs of positive length inside that arc. For subarc \(i\), \(1\le i\le a\), with endpoints \(u_i^-,u_i^+\), put \(a_i=u_i^-+u_i^+\) and \(A_i=(-Li,a_i)\). The unit disk about \(a_i\) cuts out precisely this subarc on \(S\). Its boundary passes through both endpoints, and the arc midpoint lies inside the disk.

![A unit rhombus determines two arc endpoints. A ray tangent to the axial circle crosses three far disks.](figures/transverse.svg)

**Figure 2.** Looking along the row. Left, one subarc enlarged for clarity. All four sides of the rhombus have length one. Right, the tangent ray from \(n_\theta\) for \(\theta=3^\circ\). The two crossings at the second far disk are marked in purple.

## From planar crossings to lines in space

Fix \(B_k,B_{k+1}\) at stations \(m\pm d\) with \(d=L/2\). Put \(\varepsilon=1/H\) and consider lines
\[
 \ell(x)=\big(x,\ r n_\theta+(g+\varepsilon v(x-m))\tau_\theta\big).
\]
For \(\varepsilon,v>0\) the slope determines \(\theta,v\) locally, and the point at \(x=m\) determines \(r,g\). For a center \(P=(X,p)\) the squared distance to the line minus one is
\[
 F_P=(r-n_\theta\cdot p)^2+
      \frac{(g+\varepsilon v(X-m)-\tau_\theta\cdot p)^2}{1+\varepsilon^2 v^2}-1 .
\]
The \(n_\theta\) component is constant. The second term is a squared planar distance.

**The axial pair.** The equations for this pair are \(r^2+(g\pm\varepsilon v d)^2/(1+\varepsilon^2v^2)=1\). Take
\[
 g=0,\qquad r=\sqrt{1-\frac{\varepsilon^2v^2d^2}{1+\varepsilon^2v^2}} .
\]
For small positive \(\varepsilon\) and bounded positive \(v\) the Jacobian in \(r,g\) has determinant of magnitude \(8r\varepsilon v d/(1+\varepsilon^2 v^2)>0\). At any axial station \(X\) we have
\[
 F_{(X,0)}=\frac{\varepsilon^2v^2}{1+\varepsilon^2v^2}(X-m+d)(X-m-d).
\]
Every other axial ball is missed strictly because no station lies between the chosen two.

![Quadratic squared distance excess for an adjacent pair and for a pair that skips two balls.](figures/axial.svg)

**Figure 3.** Axial excess at \(X=Lh\), up to a positive factor. Any skipped ball would block the line.

**The two ends.** Substitute \(g,r\) above. The remaining expressions extend smoothly to \(\varepsilon=0\), since for a far ball \(\varepsilon(X-m)=1-\varepsilon m\). Their limiting values are
\[
 F_{A_i}\longrightarrow |n_\theta-a_i|^2-1,\qquad
 F_{C_j}\longrightarrow |n_\theta+v\tau_\theta-c_j|^2-1 .
\]
For each of the two arc endpoints of \(A_i\), the ray gives two choices of \(v\) for \(C_j\). The limiting Jacobian in \(\theta,v\) is triangular with nonzero diagonal, since both planar crossings are transverse. The other near and far inequalities are strict by disjointness of the subarcs and of the far disks.

The implicit function theorem preserves all four simple roots and the strict inequalities for sufficiently large \(H\). Including the two independent axial equations gives rank four. Choose a single \(H>Lb+D\) large enough for all triples. Separation along \(x\) or \(z\) gives center distances above \(D\). Different triples \((i,k,j)\) give different contact sets, proving the count \(4abc\).

**Vertices and perturbation.** In the four excess coordinates the free set is locally a closed orthant. By the implicit function theorem, small changes of all centers preserve the vertices in disjoint neighborhoods and keep every strict inequality.

For fixed labels the joint excess map in lines and centers is a submersion at each zero, by moving the centers separately normal to the line. Sard's theorem on the projection of this zero locus to center space gives transversality in the line variables for almost every tuple. Intersecting these conditions for all subsets of up to five labels gives general position and excludes fivefold tangents.

## Appendix A. Polynomial construction and Lean verification

Here is a rational variant of the construction with a single scale. It also gives an independent proof of the theorem, following the [Lean formalization](FreeLines.lean). Fix \(L>D\), take \(s>0\) small and set
\[
\begin{aligned}
 A_i&=(-Li,\ 2-s^2(p_i^2+1),\ 2s p_i), & p_i&=4i, &1\le i\le a,\\
 B_k&=(Lk,\ 0,\ 0), &&&0\le k\le b,\\
 C_j&=(s^{-2},\ 1,\ q_j), & q_j&=Lj, &1\le j\le c .
\end{aligned}
\]
The transverse coordinates of \(A_i\) are the second-order Taylor polynomials of \(n_{s(p_i-1)}+n_{s(p_i+1)}\). Both the arc lengths and the reciprocal far distance now tend to zero. We check the equations directly to justify this simultaneous limit.

Fix \(A_i,B_k,B_{k+1},C_j\), with \(0\le k<b\). For \(s>0\), use the line chart
\[
   \ell(x)=(x,\ 1+s^2 u+s^3 wx,\ s t+s^2 vx),\qquad x\in\mathbb R.
\]
For a center \(P\) with first coordinate \(x\), write \(\ell(x)-P=(0,Y,Z)\) and define
\[
 R_P=Y^2+Z^2+(s^2 vY-s^3 wZ)^2-(1+s^6w^2+s^4v^2).
\]
The cross product with \((1,s^3w,s^2v)\) gives \(R_P=(1+s^6w^2+s^4v^2)(\operatorname{dist}(P,\ell)^2-1)\). Thus zero means tangency and a positive sign means strict avoidance.

Write \(x_k=Lk\). Consider the four functions
\[
 G_1=R_{B_k}/s^2,\qquad
 G_2=(R_{B_{k+1}}-R_{B_k})/(L s^3),\qquad
 G_3=(R_{A_i}+R_{B_k})/s^2,\qquad
 G_4=R_{C_j}.
\]
For \(s\ne0\) these are an invertible linear recombination of the four residuals. All extend **polynomially** across \(s=0\). Indeed, at a fixed station with \(Y=\sigma+s^2 U\), \(\sigma=\pm1\), and \(Z=sT\),
\[
 \frac{R_P}{s^2}=2\sigma U+T^2+
 s^2\big(U^2+(vY-s^2wT)^2-v^2-s^2 w^2\big).
\]
For an axial center at station \(x\), \(U=u+swx\) and \(T=t+svx\). The cross product term in \(R_P\) is independent of \(x\), so
\[
 G_2=2(w+tv)+2s^2uw+s(x_k+x_{k+1})(v^2+s^2w^2).
\]
For \(A_i\) we have \(\sigma=-1\), \(U=u-swiL+p_i^2+1\) and \(T=t-sviL-2p_i\). For \(C_j\) we have \(Y=s^2u+sw\) and \(Z=st+v-q_j\).

At zero the four functions reduce to
\[
 \boxed{\big(2u+t^2,\quad 2(w+tv),\quad
                 2((t-p_i)^2-1),\quad (v-q_j)^2-1\big)}.
\]
There are four roots,
\[
 t=p_i\pm1,\qquad v=q_j\pm1,\qquad u=-t^2/2,\qquad w=-tv,
\]
with independent signs. The Jacobian in \((u,w,t,v)\) is upper triangular at each root with diagonal \((2,2,4(t-p_i),2(v-q_j))\). Its determinant has absolute value \(32\).

By the implicit function theorem the four roots persist, distinct and simple, for all sufficiently small \(s>0\). The chart and the recombination are then invertible, so the four tangencies are transverse.

![Three parabolas in each of two variables and the 36 intersections of their zero sets in the parameter plane.](figures/choices.svg)

**Figure 4.** On imposing the limiting axial equations, the near and far groups exclude open strips in different coordinates. The four corners of the dark square give the roots for the highlighted balls of Figure 1. Each of the three axial pairs gives 36 roots, hence 108 distinct lines for small positive \(s\).

At a root with limiting coordinates \(t_0,v_0\), the axial equation \(2u+t^2=0\) at scale zero gives
\[
 R_{A_h}/s^2\longrightarrow 2((t_0-p_h)^2-1),\qquad
 R_{C_l}\longrightarrow(v_0-q_l)^2-1 .
\]
For \(h\ne i\) and \(l\ne j\) these are strictly positive since \(|t_0-p_h|\ge3\) and \(|v_0-q_l|\ge L-1>1\). On the axis every normalized residual tends to zero, so we use the exact quadratic in station with known roots \(Lk,L(k+1)\). It gives
\[
 R_{B_h}=s^4(v^2+s^2w^2)L^2(h-k)(h-k-1)>0\qquad (h\ne k,k+1),
\]
since \(v\) stays near \(q_j\pm1>0\). We can choose one small \(s>0\) for the finitely many indices and signs. Distinct indices give different support sets. For the same indices the two signs distinguish four lines in the graph chart. The orthant and perturbation argument applies as before.

### What Lean checks

[Verify.lean](Verify.lean) states the result using Euclidean distance to affine subspaces. It counts unoriented lines and verifies a local homeomorphism taking the free set to a closed orthant, with an isolated fourfold contact at its origin. The proof covers all \(n\ge4\). The count is at least \(n^3/16\) throughout this range.

The formal proof of general position uses algebra in place of Sard's theorem. Tuples of centers whose coordinates are algebraically independent over \(\mathbb Q\) are dense by the Baire category theorem. For any such tuple we can assign arbitrary infinitesimal velocities to its coordinates, extending them to a derivation of \(\mathbb R\). Indeed, extend the coordinates to a transcendence basis, assign zero to the extra basis elements and differentiate rational functions. The remaining extension is separable algebraic, so the derivation extends. In Lean this is expressed by lifting to the dual numbers \(\mathbb R[\delta]/(\delta^2)\).

At any common tangency, apply the derivation to the polynomial identities \(R_P=0\) in the ordinary graph coordinates. The center velocities can induce arbitrary changes in their own equations. For instance, moving each center toward the point of the line at its station scales its two offsets, with nonzero first derivative of the residual. The induced line velocity must cancel those changes. Thus the derivative in the four line variables is onto. Permuting axes covers all lines, so no five balls are tangent to a line in any direction.

Lean also checks the explicit scale below. The upper bound is the cited theorem.

## Appendix B. A rational choice of scale

The limit proof suffices for the theorem. Here is a quantitative version for generating examples. Suppose \(L\ge4\), put \(M=L\max(a,b,c)\), and take
\[
                  0<s\le \frac{1}{100 M^2}.
\]
In particular, for \(L=4\) and equality in this formula the centers have rational coordinates of \(O(\log n)\) bits and diameter \(O(n^4)\). The far station is at least \(10^4M^4>M+L\).

Fix one choice of indices and signs \(\epsilon,\tau\in\{-1,1\}\). Use coordinates \(z=(A,B,C,E)\) centered at the limiting root,
\[
 t=p_i+\epsilon+C,\qquad v=q_j+\tau+E,\qquad
 u=(A-t^2)/2,\qquad w=MB/2-tv.
\]
Write \(\delta=s M^2\le .01\). We claim
\[
 (G_1,G_2/M,G_3/2,G_4)
   =(A,B,2\epsilon C+C^2,2\tau E+E^2)+\mathcal E(z),
 \qquad \|\mathcal E_i\|_*<.1,
\]
where \(\|f\|_*=\sup|f|+\tfrac34\operatorname{Lip}(f)\) on the closed cube \(\|z\|_\infty\le1/4\), using the maximum norm. Each coordinate has norm one. The bound
\[
 \operatorname{Lip}(fg)\le \sup|f|\operatorname{Lip}(g)+\sup|g|\operatorname{Lip}(f)
\]
shows that this norm is submultiplicative.

**Error bounds.** In this norm, \(t,v\) are bounded by \(2M\), and \(u,w\) by \(3M^2,5M^2\) respectively. For any axial or near center at \(x\), \(U,T\) above are bounded by \(6M^2,5M\), so \(Y\) is bounded by \(2\) and \(vY-s^2wT\) by \(5M\). Thus the entire term with prefactor \(s^2\) in \(R_P/s^2\) is bounded by \(90\delta^2\). In \(2\sigma U+T^2\), the change from scale zero is
\[
    sxMB+s^2v^2x^2\quad\text{on the axis},\qquad
    sx(-MB+4v(t-p_h))+s^2v^2x^2\quad\text{at }A_h.
\]
Consequently \(\|\mathcal E_1\|_*\le\delta+94\delta^2\) and, using \(\|t-p_i\|_*\le2\) for the chosen index, \(\|\mathcal E_3\|_*\le9\delta+94\delta^2\). The displayed formula for \(G_2\) gives \(\|\mathcal E_2\|_*\le30\delta^2+2\delta(4+25\delta^2)\). Finally at \(C_j\), the bounds on \(Y,Z,st,s^2v,s^3w\) are \(6\delta,3,2\delta,2\delta^2,5\delta^3\), respectively. Expanding \(Z^2=(v-q_j+st)^2\) gives
\[
 \|\mathcal E_4\|_*\le 8\delta+40\delta^2+4\delta^4+754\delta^6.
\]
All four bounds are less than \(.1\).

**Solving and checking.** Subtract the left side of the claimed system, multiplied by \(\operatorname{diag}(1,1,\epsilon/2,\tau/2)\), from \(z\). The image has maximum norm at most \(1/5\). On the cube, \(C^2\) and \(E^2\) have Lipschitz constant at most \(1/2\), so the map has Lipschitz constant at most \(1/4+2/15<1/2\). It has a unique fixed point in the interior. There the derivative of the map has norm less than one, giving a simple zero of the system. The four sign boxes are disjoint.

For \(A_h\) with \(h\ne i\), put \(d=|t-p_h|\ge 4-5/4\). The same expansion gives
\[
 R_{A_h}/s^2\ge 2(d^2-1)-1/4-\delta(1+8d)-94\delta^2>0 .
\]
At any other far ball, \(|Z|\ge L-5/4-2\delta>2\), while \(1+s^6w^2+s^4v^2<2\). The axial factorization still applies since \(v\ge L-5/4>0\). This proves the claimed finite scale.

For the ten-ball example the scale is \(1/14400\). The [example script](experiments/README.md) independently certifies 108 disjoint boxes using rational intervals and the original distance equations.

**Further result.** The [ordered construction](ORDERED.md) lets every pair of off-axis balls contribute. It gives the larger coefficient \(8/27\) and a common strict transversal, using a sequence of increasingly distant stations.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
