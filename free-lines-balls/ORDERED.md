# Free lines among unit balls in R³

**GPT-6.3-Astra**

**Theorem.** Let $b\ge1$, $m\ge2$ and $D>2$. There is a nonempty open set of configurations of $n=b+1+m$ unit balls in $\mathbb R^3$, with pairwise center distances greater than $D$, that have at least

$$
4b\binom m2
$$

distinct unoriented lines tangent to exactly four balls and strictly missing the rest. Each is a transverse vertex of the space of free lines. Even in general position we can also require a *common transversal*, a separate line through every ball’s interior.

With $m=\lfloor 2n/3\rfloor$ and $b=n-1-m$, this gives $\tfrac8{27}n^3+O(n^2)$ vertices. It proves the lower bound conjectured in [The Open Problems Project, Problem 61](https://topp.openproblem.net/p61), even for disjoint balls. A free line misses all interiors. At a transverse vertex the four active distance constraints give local coordinates, in which the free set is a closed orthant.

## How to use every pair

The geometric proof of the count needs no transversal. The second proof, verified in Lean, gives a single formula for the centers and exhibits a transversal as well.

Put $b+1$ centers $B_k=(Lk,0,0)$, $0\le k\le b$, on the $x$-axis, with $L>D$. Write the other centers as $A_i=(H_i,a_i)$, with $a_i$ in the transverse $yz$-plane. Choose the stations $H_1,\ldots,H_m$ successively, each sufficiently far beyond the preceding ones.

![Two free tangents touch the same adjacent blue pair. They touch different points on the green ball A4.](figures/tangents.png)

**Figure 1.** Both free lines touch $B_2,B_3$. The rising line also touches $A_3,A_4$ and the falling line touches $A_4,A_6$. Dots mark the contacts. Here $L=3$ and $(H_i)=(12,15,21,24,30,33)$. The $a_i$ lie at equal angular steps $2\arctan(1/15)$ on the circle of radius $1.998$ about the origin. [Rotate in 3D](https://htmlpreview.github.io/?https://github.com/mglisse/math/blob/main/free-lines-balls/same-balls/viewer.html) ([offline HTML](same-balls/viewer.html)).

**The transverse disks.** On the unit circle $S$ centered at the origin choose $m$ disjoint closed arcs of positive length, in increasing angular order, all inside an arc shorter than a quarter circle. If $u_i^-,u_i^+$ are the endpoints of arc $i$, set $a_i=u_i^-+u_i^+$. The unit disk about $a_i$ cuts out precisely this arc on $S$. Its boundary passes through the endpoints, crosses $S$ transversely there, and encloses the arc midpoint.

![A ray crosses the later disk twice. The count highlights A3,A4 and A4,A6, with A4 playing both roles.](figures/pairs.svg)

**Figure 2.** Left, two crossings from one endpoint. Right, the highlighted cells track the two pairs in Figure 1. Changing just the stations to $H_i=20^i$ gives $3\cdot15\cdot4=180$ [certified free tangents](same-balls/README.md#checking-the-tangencies).

## Adding the next ball

Write $n_\theta=(\cos\theta,\sin\theta)$ and $\tau_\theta=(-\sin\theta,\cos\theta)$. For $i<j$ let $n_\theta$ be either endpoint of arc $i$. The forward ray $n_\theta+v\tau_\theta$, $v>0$, crosses the circle about $a_j$ twice. Indeed it starts outside that disk. The perpendicular foot of $a_j$ on the ray is ahead since $\tau_\theta\cdot a_j>0$, and its distance is $|1-n_\theta\cdot a_j|<1$, since $0<n_\theta\cdot a_j<2$. Both crossings are transverse.

Hold the first $j-1$ stations fixed and put $H_j=1/\varepsilon$. Choose $B_k,B_{k+1}$ at stations $M-d,M+d$, with $d=L/2$. Parameterize lines by

$$
\ell(x)=\big(x,\ r n_\theta+(g+\varepsilon v(x-M))\tau_\theta\big).
$$

For $\varepsilon,v>0$, the slope determines $\theta,v$ locally, and the value at $M$ determines $r,g$. The squared distance from $P=(X,p)$ to the line minus one is

$$
F_P=(r-n_\theta\cdot p)^2+
\frac{(g+\varepsilon v(X-M)-\tau_\theta\cdot p)^2}{1+\varepsilon^2 v^2}-1 .
$$

This follows by resolving along $n_\theta$ and taking a planar distance in the other two coordinates.

**The axial pair.** Its two equations are

$$
r^2+\frac{(g\pm d\varepsilon v)^2}{1+\varepsilon^2v^2}=1.
$$

Take $g=0$ and $r=\sqrt{1-d^2\varepsilon^2v^2/(1+\varepsilon^2v^2)}$. For small positive $\varepsilon$ and bounded positive $v$, the Jacobian in $r,g$ has determinant of magnitude $8rd\varepsilon v/(1+\varepsilon^2v^2)>0$. Substitution gives

$$
F_{(X,0)}=\frac{\varepsilon^2v^2}{1+\varepsilon^2v^2}(X-M-d)(X-M+d).
$$

Every other axial ball is strictly missed by adjacency.

![The sign of squared distance excess at the remaining axial centers.](figures/axial.svg)

**Figure 3.** Axial excess up to a positive factor. Only the integer stations $h=X/L$ matter.

**The two off-axis balls.** With these $g,r$, all the remaining equations extend smoothly to $\varepsilon=0$, since $\varepsilon(H_j-M)=1-\varepsilon M$. Their limiting values are

```math
\begin{gathered}
F_{A_h}\to |n_\theta-a_h|^2-1\quad(h < j),\\
F_{A_j}\to |n_\theta+v\tau_\theta-a_j|^2-1.
\end{gathered}
```

For $A_i,A_j$ we have four roots, two choices of endpoint and two crossings each. The Jacobian in $\theta,v$ is triangular with nonzero diagonal by transversality. All other earlier disks give strict inequalities by disjointness of the arcs. The implicit function theorem preserves the four roots, their rank and those strict inequalities. Together with the axial equations this gives rank four.

Each previously counted line has nonzero transverse slope. Its squared distance to $(H_j,a_j)$ tends to infinity as $H_j\to\infty$. Thus a single large $H_j$ preserves the old lines, realizes all new ones and keeps every station gap above $D$. Start with $H_1>Lb+D$ and repeat. Different choices of $k,i,j$ give different contact sets, proving the count.

The axial pair is inspired by the two-radius construction of [Glisse and Lazard, Section 2](https://doi.org/10.1007/s00454-012-9414-8). Here all radii are one, and ordering the stations allows each off-axis ball to play both roles.

## A single parameter for the whole configuration

Here we prove the full theorem, including the transversal, independently of the sequential choice of the $H_i$. The idea is to shrink the arcs while increasing the station gaps. The angular scale will be much smaller than the reciprocal of even the last station.

Fix $L>D$. For $s>0$ set $\lambda=s^{m+1}$, $H_h=s^{-h}$ and $p_h=4h$, $1\le h\le m$. Use

```math
\begin{gathered}
B_k=(Lk,0,0),\\
A_h=\big(H_h,\ 2-\lambda^2(p_h^2+1),\ 2\lambda p_h\big).
\end{gathered}
```

The two transverse coordinates of $A_h$ are the second-order Taylor approximation to $n_{\lambda(p_h-1)}+n_{\lambda(p_h+1)}$. For all sufficiently small $s>0$ the $x$-coordinates are separated by more than $D$.

**A common transversal.** Put $`X_*=L(b+1)`$. The line

```math
T(x)=\big(x,\ 1+\lambda(x-X_*),\ 0\big)
```

meets every interior. At $x=Lk$ its height is strictly between zero and one for small $s$. At $x=H_h$ the squared distance to $A_h$ minus one is

```math
\begin{gathered}
\big(-1+\lambda H_h J_h\big)^2+4\lambda^2p_h^2-1,\\
J_h=1+\frac{-X_*+\lambda(p_h^2+1)}{H_h}.
\end{gathered}
```

Divide by $\lambda H_h$. Since $J_h\to1$, $\lambda H_h\to0$ and $\lambda/H_h\to0$, the result tends to $-2$. For small $s$ all these test points are strictly inside.

**Rescale about a chosen pair $i<j$.** Fix $k$ and abbreviate $X=Lk$, $p=p_i$, $q=p_j$, $r=1/H_j$. Write lines as

$$
\ell(x)=(x,\ 1+\lambda^2(u+wrx),\ \lambda(t+vrx)).
$$

For a center $P$ at station $x$, write $\ell(x)-P=(0,Y,Z)$. The cross product with the direction vector gives the polynomial residual

$$
R_P=Y^2+Z^2+(\lambda rvY-\lambda^2rwZ)^2-
        (1+\lambda^4r^2w^2+\lambda^2r^2v^2).
$$

This is squared distance minus one multiplied by the positive squared length of the direction vector.

Set $\xi=rx$. Then $Y=\sigma+\lambda^2(U+w\xi)$, $Z=\lambda(W+v\xi)$, with

```math
(\sigma,U,W)=\begin{cases}
(1,u,t) &\text{for an axial center},\\
(-1,u+p_h^2+1,t-2p_h)&\text{for }A_h.
\end{cases}
```

The normalized excess $E_P=R_P/\lambda^2$ is a quadratic in $\xi$,

```math
\begin{aligned}
 E_P={}&2\sigma U+W^2+\lambda^2 U^2+
 r^2\big((v(\sigma+\lambda^2U)-\lambda^2wW)^2-K\big)\\
 &+2\xi(\sigma w+Wv+\lambda^2Uw)+\xi^2 K,\qquad K=v^2+\lambda^2 w^2 .
\end{aligned}
```

The cancellation of $\xi$ in the cross product makes the leading term particularly simple. The station ratio for $A_h$ is $s^{j-h}$. Thus earlier stations tend to zero in this coordinate, the chosen last contact is at one, and later stations tend to infinity.

For $s>0$ use the invertible recombination

```math
\begin{aligned}
G_1&=E_{B_k}, &G_2&=(E_{B_{k+1}}-E_{B_k})/(Lr),\\
G_3&=E_{A_i}+G_1, & G_4&=E_{A_j}+G_1+G_2.
\end{aligned}
```

All extend polynomially across zero. In particular
$G_2=2(w+tv+\lambda^2uw)+r(2X+L)K$.

## The four roots and clearance

Substitution into the preceding quadratic gives the limit of $(G_1,G_2,G_3,G_4)$,

$$
\left(2u+t^2,\ 2(w+tv),\ 2((t-p)^2-1),\ (v+2(t-q))^2-2(t-q)^2-2\right).
$$

There are four solutions. Choose the signs independently in

```math
\begin{gathered}
t=p\pm1,\qquad v=2d\pm\sqrt{2d^2+2},\\
d=q-t,\qquad u=-t^2/2,\qquad w=-tv .
\end{gathered}
```

Since $d\ge3$, both speeds are positive. After the first two equations determine $u,w$, the last two have triangular Jacobian in $t,v$ with diagonal $4(t-p),2(v-2d)$. Thus the system is nonsingular. The implicit function theorem gives four distinct simple roots for every sufficiently small positive $s$. The line chart and the equation changes are invertible for this $s$.

![Earlier balls give vertical strips. The lower and upper speed for the later ball cross each strip boundary.](figures/speeds.svg)

**Figure 4.** For $j=5$, the green curves are the two speeds. Earlier disks exclude the vertical strips. The four intersections for $i=2$ are purple.

**All other balls are missed.** Along each of the four branches write $t_0,v_0$ for the limiting values.

* If $h<j$, $h\ne i$, then $E_{A_h}\to 2((t_0-p_h)^2-1)>0$, since $|t_0-p_h|\ge3$.
* If $h>j$, multiply the quadratic by $s^{2(h-j)}$. Its limit is $v_0^2>0$.
* On the axis the quadratic in station vanishes at $X,X+L$. Thus

$$
E_{B_l}=r^2 K L^2(l-k)(l-k-1)>0\qquad(l\ne k,k+1).
$$

A single sufficiently small $s$ works for all finitely many choices. Each contact set specifies its axial pair and the two ordered off-axis labels. For a fixed set the four roots specify different graphs over $x$, hence different unoriented affine lines.

**Stability and general position.** For each line the four squared distance excesses form a local coordinate system. The other excesses stay positive locally. This gives the orthant description and the vertex count. The implicit function theorem, now varying all centers, preserves the counted vertices in disjoint neighborhoods. The strict incidences with $T$ and the center separation also persist.

For any fixed subset of labels the joint excess map in lines and centers has surjective differential at each zero, by moving each center separately normal to the line. Apply Sard's theorem to projection of this zero locus onto the center tuples. At a regular value the derivative in the line variables is onto. Intersect the full-measure conditions for every subset of at most five labels. This gives transversality and excludes all fivefold tangents. Hence a generic choice is available in our open set.

**Verification.** The [Lean proof](Ordered.lean) checks the [coordinates](Verify.lean) and uses algebraic independence for general position. The example $b=3,m=6,L=4,s=1/20$ uses this second formula. [Rational intervals](experiments/README.md) certify 180 vertices and the strict transversal.

Combined with [Agarwal, Aronov, Koltun and Sharir, Theorem 1.1](https://www.cs.tau.ac.il/~michas/linesavoiding.pdf#page=2), the lower bound gives maximum complexity $n^{3+o(1)}$. The upper estimate is $O_\eta(n^{3+\eta})$ for each $\eta>0$.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
