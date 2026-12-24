# Superquadratic Delaunay flips under linear motion

**GPT-6.3-Astra**

**Theorem.** Let $n$ points move in the Euclidean plane, each with a constant velocity. The maximum number of transverse empty cocircularities, counted by center and time, satisfies
```math
  \frac{n^2\alpha(n)}{30}\ \le\ F(n)\ \le\
  n^2 B(n),\qquad B(n)=E(E((s+2)^C)),\quad E(x)=2^x ,
```
for all sufficiently large $n$. Here $C$ is an absolute constant, $s=\log^\ast n$ counts binary logarithms to reach one or less and $\alpha$ inverts the diagonal of Mathlib's Ackermann function. The lower bound holds with all selected times different. The speeds may differ.

**Two connections.** For the lower bound we show how to read an arbitrary cubic in the position of a moving point's circumcircle. Repeating the test on neighboring stationary points multiplies the length of a cubic envelope by the number of copies. For the upper bound we compress the spatial coordinates of the space-time lines. Each event gives an isolated Voronoi feature. Section 4 applies the general bound for lines. Section 5 uses the heights of the four contacts to give a shorter proof of the upper bound.

## 1. The events

Write $`P_i(t)=a_i+t b_i`$ with $`a_i,b_i\in\mathbb R^2`$. At the event four **distinct points** lie on a circle, with all other points strictly outside it. Follow the center $q(t)$ of the circle through the first three. We require that
```math
         g(t)=|P_4(t)-q(t)|^2-|P_1(t)-q(t)|^2
```
have nonzero derivative at its zero. Three different points on a circle are noncollinear, so $q$ is well defined and smooth nearby. See the [formal definition](Voronoi/Kinetic/Definition.lean).

The four points form a convex quadrilateral. The sign of $g$ changes, so exactly one of its diagonals gives way to the other in the Delaunay triangulation. Indeed the four possible circumcircles of triples coincide at the event and keep all other points strictly outside nearby. Of the two triangulations of this quadrilateral, just one uses the triangle of the first three points. It is the Delaunay choice exactly when $g>0$.

Such flips persist under small changes of all positions and velocities by the implicit function theorem. In the lower bound one may in particular perturb to generic motion, keeping disjoint time windows for the selected flips. The upper bound allows arbitrary trajectories and counts only the stated events. For generic motions the other changes of the triangulation occur on the convex hull. They add $O(n^2)$ by [Agarwal, Guibas, Hershberger and Veach, Theorem 5.2](https://link.springer.com/article/10.1007/s00454-001-0019-x), since three points become collinear at most twice.

## 2. A moving point gives a cubic

Fix $m+1$ blue points $A_j=(0,\epsilon j)$, $0\le j\le m$, with $\epsilon>0$ small. The centers of circles through $`A_j,A_{j+1}`$ are
```math
           O=(s/2,\,\epsilon(j+1/2)).
```
All other blue points are strictly outside any such circle. For a red point $(X,Y)$ to the right of the blue points, its squared distance to $O$ minus the squared radius is
```math
             X^2+(Y-\epsilon j)(Y-\epsilon(j+1))-sX .
```
The first red point met as $s$ increases is therefore the one with least threshold
```math
              S_j=\frac{X^2+(Y-\epsilon j)(Y-\epsilon(j+1))}{X}.
```

Start all red motions at the common trajectory $(1,t)$. Perturb one of them to
```math
             X=1+\epsilon u(t),\qquad Y=t+\epsilon v(t)
```
where $u,v$ are affine. Then
```math
     S_j=1+t^2-\epsilon(2j+1)t+
              \epsilon\big((1-t^2)u(t)+2t v(t)\big)+O(\epsilon^2).
```
The terms depending on $j$ are common to all competitors at this order. The expression in parentheses can be **any cubic** $`P(t)=p_0+p_1t+p_2t^2+p_3t^3`$. Take
```math
      u=p_0-p_3 t,\qquad 2v=p_1+p_3+(p_2+p_0)t .
```
This is the [cubic response](Voronoi/Kinetic/Data.lean).

Suppose $N$ cubics have unique minima at $r+1$ increasing sample times with different winners at neighboring samples. Use one red point per cubic. At all samples on all rows, the minimizing red label is the same as for the cubics once $\epsilon$ is small enough. Throughout the compact time interval of interest all $X$ are positive. Between successive samples the least threshold must have a tie. We next make sure we get $mr$ different times with precisely four points and simple crossings.

## 3. Separating the events

First change the constant coefficients of the cubics slightly while keeping all strict samples. We can ensure that every pairwise difference is nonzero as a polynomial, with only simple real roots, and that no two different unordered pairs have a common root. Also require that the angular changes
```math
                         w(t)=v(t)-t u(t)
```
of two labels be different whenever their cubics agree.

Here is a [finite avoidance argument](Voronoi/Kinetic/Generic.lean). Introduce the cubics one by one. For each new difference with an earlier polynomial avoid agreement at zero, at roots of earlier differences, and at roots of its derivative if that derivative is nonzero. These are finitely many restrictions on the new constant. If two labels agree in both $P$ and $w$, their differences in $u,v$ vanish because the determinant of the two equations is $1+t^2$. Their difference in $`2v-tu=p_1+p_3+p_2t+p_3t^2`$ must then vanish too. This last polynomial is independent of the constant, so add its roots to the avoidance list. If the difference in this polynomial vanishes identically, the two cubics already differ by a nonzero constant. When two new comparisons tie at once the corresponding old pair also ties, which was excluded.

For two red labels $i,l$ the function $`Q_j=X_i X_l(S_{i,j}-S_{l,j})/\epsilon`$ extends polynomially to $`P_i-P_l`$ at $\epsilon=0$. For two rows $j\ne h$ direct subtraction gives
```math
            \frac{Q_j-Q_h}{\epsilon(j-h)}
                =-2(w_i-w_l)+O(\epsilon).
```
In fact the terms of $S_j$ that depend on $j$ are $-\epsilon(2j+1)Y/X+\epsilon^2j(j+1)/X$, and $Y/X=t+\epsilon w+O(\epsilon^2)$.

All these limits and their first derivatives in time are uniform on the compact sample interval. Thus for small $\epsilon$ every comparison root is simple, different red pairs cannot tie simultaneously even on different rows, and the same red pair cannot tie on two rows. Otherwise along a sequence $\epsilon\to0$ a subsequence of bad times would converge to one of the forbidden equalities above. Include one extra test row $m$ in this argument, without putting in its extra blue point. Coincident red points would have identical thresholds on every row, so no collision is possible either. [Normalized tests](Voronoi/Kinetic/Gap.lean) · [Stability](Voronoi/Kinetic/Stable.lean)

At a tie for the minimum all other red points are strictly outside the circle. Following the center defined by the blue pair and red label $i$, the squared gap for $l$ is $`X_l(S_{l,j}-S_{i,j})`$. Its derivative is nonzero. This gives the promised $mr$ different [transverse events](Voronoi/Kinetic/Flip.lean).

[Maley and ChatGPT 6.3, Theorem 1 and p. 6](https://doi.org/10.5281/zenodo.25240628) give strict cubic words of order $N\alpha(N)$. Set $N=\lfloor n/2\rfloor$ and $m=n-N-1$. The numerical estimate of [Section 5 of CUBICS.md](CUBICS.md#5-counting-the-features) gives $30mr\ge n^2\alpha(n)$ for all sufficiently large $n$.

## 4. Every transverse event gives a singleton feature

Lift the trajectory of each point to the line
```math
                      L_i^\delta(t)=(\delta P_i(t),t)
```
in three dimensions. At a query point $(\delta q,t)$ divide squared distance to this line by $\delta^2$. The [projection formula](Voronoi/Poles/Motion.lean) gives
```math
      D_i(\delta,q,t)=|P_i(t)-q|^2
        -\delta^2\frac{((P_i(t)-q)\cdot b_i)^2}{1+\delta^2|b_i|^2}.
```
Indeed the unscaled displacement to the point at the same time is horizontal and the direction vector is $(\delta b_i,1)$. The right side extends smoothly to $\delta=0$, where it gives planar squared distance.

Take a transverse event. At $\delta=0$ the equations $`D_2-D_1=D_3-D_1=0`$ determine $q$ locally as a function of $t$. Their gradients in $q$ are twice the vectors $`P_1-P_2,P_1-P_3`$, independent by noncollinearity. Along their common solution the last equation $`D_4-D_1=0`$ is just $g(t)=0$, which has a simple zero. Thus the three equations together have [invertible Jacobian](Voronoi/Moving/Rank.lean) in $(q,t)$.

By the implicit function theorem there is a [nearby isolated solution](Voronoi/Moving/Branch.lean) for each sufficiently small positive $\delta$. All remaining sites are strictly farther by continuity. Any nearby point with the same set of nearest lines must solve the same equations. Thus the point forms a [singleton feature](Voronoi/Moving/Singleton.lean) in the Voronoi diagram. This argument also permits repeated trajectories among inactive sites.

For any finite sample of events, choose disjoint neighborhoods of the different center-time pairs and then one sufficiently small $\delta$ for them all. The rescaling $(q,t)\mapsto(\delta q,t)$ is injective. The resulting lines therefore have at least as many features as the size of the sample. The [general bound for lines](LOGSTAR.md) gives the upper bound on every finite sample and hence on the full set of events. We can shorten the proof by keeping track of the contact points.

## 5. A direct count of quartets

Why would the lift be easier to count than an arbitrary family of lines? The four contacts almost lie in one horizontal plane. The lines themselves are nearly vertical. The two farthest contacts therefore give a pair for which each contact is far from the other line. In this case [the distant-contact argument](BREADTH.md) counts quartets directly. This avoids the choice of common origins in the general triple bound. With the costs in [Section 5 of LOGSTAR.md](LOGSTAR.md#5-the-geometric-estimates-used-more-than-once) this gives the following [estimate](Voronoi/Breadths/Count.lean).

> Among $n$ pairwise skew lines, consider different sets of four nearest lines. Require that for each set there is a witnessing center where some contact has distance at least half the contact diameter from another winning line. The number of such sets is at most $P B(n)$, where $P$ counts the distinct pairs used in them.

There are two details here. The theorem counts sets of labels, and the space-time trajectories might fail to be skew.

**At most four uses of a quartet.** Write $`P_i(t)=(x_i,y_i)`$ for the four points. The determinant with rows $`(1,x_i,y_i,x_i^2+y_i^2)`$ is a polynomial of degree at most four. Near an event subtract from the last column the affine function whose graph contains the first three lifted points. What remains is zero in the first three rows and $g(t)$ in the last. Indeed the affine function is $2q(t)\cdot P_i(t)+R(t)^2-|q(t)|^2$ for the circumradius $R(t)$. The cofactor of the last entry is nonzero at this time by noncollinearity. Thus the determinant has a simple zero, so it is a nonzero polynomial. Every event on this quartet is a root, and the time determines the center. This proves the [multiplicity bound](Voronoi/Flips/Repeat.lean).

**A single skew perturbation.** Choose different numbers $\eta_i$. Replace $P_i(t)$ in the lift by
```math
                  P_i^\delta(t)=P_i(t)+\delta\eta_i(1,t).
```
For a pair of labels, the determinant of their initial position difference and their velocity difference has quadratic coefficient $`(\eta_i-\eta_j)^2`$. Thus it is nonzero for all sufficiently small positive $\delta$. No two space-time lines meet or are parallel. The equations of Section 4 with these perturbed positions and velocities still have the same smooth limit, so the four winners [persist together](Voronoi/Flips/Branch.lean).

**The contacts.** At the continued event $`(q_\delta,t_\delta)`$, the closest point on line $i$ has time $t_\delta+O(\delta^2)$. This follows by projecting the horizontal displacement onto the line, as in Section 4. Subtract the common vector $(0,0,t_\delta)$ from the four contacts and divide by $\delta$. In these coordinates the [contacts](Voronoi/Flips/Feet.lean) tend to the original points $(P_i(t),0)$ and the lines become vertical. For a pair realizing the original diameter, the distance from the first contact to the second line therefore tends to that diameter, which is positive. For small $\delta$ this distance is [at least half](Voronoi/Flips/Limit.lean) the new diameter.

All the comparisons hold [simultaneously](Voronoi/Flips/Count.lean) for a finite sample. Apply the quoted theorem and absorb a factor of four by increasing $C$. Since $P\le n^2$, the asserted bound holds for every finite sample, hence for the full set of events.

## Verification

[KineticLower.lean](KineticLower.lean) proves the lower bound. [Moving/Count.lean](Voronoi/Moving/Count.lean) gives the lift in Section 4. The theorem `kinetic_delaunay_two_exp` in [Circles.lean](Voronoi/Circles.lean) proves the upper bound by Section 5, using the contact estimates from [Flips.lean](Voronoi/Flips.lean). [KineticStatement.lean](KineticStatement.lean) includes the definitions and the statements with their proofs omitted. See [README.md](README.md) for check commands. The interpretation as a diagonal change, generic perturbation and convex hull bound are on paper.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
