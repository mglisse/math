# Repeated pairs with contacts in one ball

**GPT-6.3-Astra**

**The issue.** Watch a pair of lines touch empty spheres. At some observations the contacts can be very far along the two lines compared with the transverse distance we see. Can we still recognize the few pairs that keep returning through a long angular sweep?

**The idea.** Bound the travel times the separation of the two contacts. Three edges forming a path suffice. A late observation on its middle edge places those two lines close together at the scale of **each** earlier outside observation. The two outside edges can have very different spreads of directions. We keep those spreads separate until we have compared the heights of the two sphere centers.

## 1. Statement

Fix a point $O$, a unit vector $N$ and a length $H>0$. Take $n$ distinct lines in three dimensions. At a point $X$ where exactly lines $i,j$ are nearest, write $`q_i(X),q_j(X)`$ for the orthogonal projections onto the lines. Write
```math
  r=|X-q_i(X)|>0,\qquad
  \theta=\left|\frac{X-q_i(X)}{r}-N\right|,\qquad
  d=|q_j(X)-q_i(X)|.
```
Here $\theta$ measures the turn of the first inward normal from the pole $N$ by chord distance on the unit sphere.

**[Theorem](Voronoi/Cylinder.lean).** There are absolute constants $\epsilon>0$, $K\ge2$, $m\ge1$ and $C$ with the following property. Take $m$ closed intervals $`[l_k,z_k]`$ in $(0,\epsilon]$ with $`K z_k\le l_{k+1}`$. Count the ordered pairs admitting an observation with $\theta$ in **each** interval and
```math
           |q_i(X)-O|\le H,\qquad r\theta\le H,\qquad
                       H d\le\epsilon(r\theta)^2 .              \qquad\text{(1)}
```
Their number is at most $Cn$. The lines may meet or be parallel. [Expanded statement and checks](VerifyCylinder.lean)

Section 6 shows that the quadratic scale is sharp.

**How to use the estimate.** Suppose a mark at radius $r$ reports contact diameter $D\ge d$ and angle $A=D/r$. We would like to allow spatial resolution to increase quadratically with angular resolution. For example, take any one positive multiplier $M$ and use width $M a^2$ at angle $a$. If $M A^2\le D$, a block with $\theta\ge a$ and $H\le\epsilon M a^2$ satisfies
```math
                     H d\le\epsilon M\theta^2 D
                          \le\epsilon(r\theta)^2 .
```
The same argument works for different $D,A$ at every observation. The remaining two bounds in (1) say that we have a contact in a fixed ball and the transverse length is at most its radius. For $r\theta$ many times larger than $H$, one can often use [the usual angular test](ANGULAR.md) directly. The use of a common ball here differs from [the estimate with a common angular scale](DEPARTURE.md#10-longer-shifts-along-nearly-parallel-lines). Here the allowable ratio $d/r$ depends on the individual observation.

## 2. A path and one late observation

We give the proof for nonparallel directions first. We use a frame $N,T,e$ with two horizontal unit vectors $T,e$, and orient each line by its unit direction $u_i$ close to $e$. Section 5 gives the reduction to such a frame. At a witness read at the first contact we have
```math
                  X-q_i(X)=R(N+tT+xe).
```
Here $R>0$ is the height, $t$ is a positive slope comparable to $\theta$ and $|x|$ is small compared with $t$. Write $W=Rt$. We use the following working bounds, with the same $S$ throughout and $\gamma>0$ an arbitrarily small absolute constant.
```math
  |q_i(X)-O|,\ |q_j(X)-O|,\ W\le S,\qquad S d\le\gamma W^2.       \qquad\text{(2)}
```
In particular $d\le\gamma W$. The observations of each pair can be read in either order. The slope intervals are now $[A,B]\subset(0,1]$ with $4A\le t\le B/4$ at each observation. We have $|u_i-e|\le\delta$ and $|u_i\cdot N|\le\delta A$ for all active lines. Use $\delta$ sufficiently small for [the angular test with a moving origin](AXIAL.md) and then $\gamma$ sufficiently small compared with $\delta$.

**The three edges.** Write $v_t(p)=p\cdot(N+tT)$. At each step order the directions by $`v_{4A}(u_i)`$. By [the endpoint count](AXIAL.md#2-a-path-on-four-labels) it suffices to exclude a path $a,b,c,d$ with three edges $ab,cb,cd$ in the order
```math
                            a\le c\le b\le d
```
throughout sufficiently many steps. The count takes at most $12n$ ordered edges in a frame. Briefly, after orienting at the median slope, reserve the lowest incoming neighbor at each right endpoint. Two more edges from one left endpoint give a path, using the reserved edge at one of their right endpoints. Each median comparison persists on at least half the list since the projections are affine. [Path rule](Voronoi/Axial/Path.lean) · [Count](Voronoi/Cylinder/Density.lean)

**Good slopes.** Put $`Z_i=q_i(O)`$ and $`p_{ij}=q_j(Z_i)-Z_i`$. For each of $ab,ac,cb,bd,cd$ omit at most two steps so that for both $`p=u_j-u_i`$ and $p=p_{ij}$, throughout each retained interval,
```math
             |p\cdot N|+t|p\cdot T|\le2|v_t(p)|,\qquad
                       t|p|\le3|v_t(p)| .                        \qquad\text{(3)}
```
Indeed the two monomials can have comparable size in at most one interval for each vector. The second estimate follows because the vectors are perpendicular to $`u_i+u_j`$ and $u_j$ respectively. See [the projection estimates](DEPARTURE.md#3-slopes-in-a-common-frame). In particular $`D_{ij}(t)=v_t(u_j-u_i)`$ is positive throughout a good interval if $i$ precedes $j$ in our path order. The order is strict there. [Intervals](Voronoi/Cylinder/Chart.lean) · [Five comparisons](Voronoi/Cylinder/Path.lean)

**The observation to keep.** Reserve a final good step and take a witness on $cb$ there, read at $c$ with slope $s$. We claim that at any earlier good step, at the actual slope $t$ of an outside witness $ij=ab$ or $cd$,
```math
 \begin{aligned}
     \mathrm{dist}(Z_c,b)&\le400\gamma W,\\
        S |u_b-u_c|,\quad S |u_j-u_i|&\le6\gamma W.
 \end{aligned}                                                    \qquad\text{(4)}
```
Here $W$ belongs to the **outside witness**. Its height need bear no relation to the height at the reserved step. These inequalities are the central point of the proof.

## 3. Why the outside observations can see the middle pair

**Direction budget.** At any of the witnesses with $i$ below $j$ the unit normal on $i$ is perpendicular to $u_i$, and its distance from the normal on $j$ is $d/r$. More precisely
```math
  u_j\cdot(q_j(X)-q_i(X))=R (u_j-u_i)\cdot(N+tT+xe).
```
By (3), dropping $xe$ costs at most $3|x|D_{ij}(t)/t$, a small fraction of $D_{ij}(t)$. Consequently
```math
  R D_{ij}(t)\le 2d,\qquad
  S D_{ij}(t)\le 2\gamma Wt,\qquad
  S |u_j-u_i|\le6\gamma W.                                    \qquad\text{(5)}
```
The second bound uses $Sd\le\gamma W^2$. At either outside witness the middle gap $D_{cb}(t)$ is no greater than $D_{ij}(t)$, giving the second line of (4). [Contact.lean](Voronoi/Cylinder/Contact.lean)

**Offset at the last observation.** The signed distance $z$ along $c$ from $Z_c$ to the contact has absolute value at most $S$. This uses the projection of $O$ and (2). Let $R_*$ be the height here and $`W_*=R_*s`$. Apply [the station comparison at a tie](DEPARTURE.md#5-what-a-second-partner-forces) to obtain
```math
 \begin{aligned}
  |v_s(p_{cb})|&\le10(|z|+R_*D_{cb}(s))D_{cb}(s)
                     \le30S D_{cb}(s),\\
             s |p_{cb}|&\le90S D_{cb}(s).
 \end{aligned}                                                    \qquad\text{(6)}
```
For clarity, that comparison asks for $|p_{cb}|$ and $`|z|\,|u_b-u_c|`$ small compared with $W_*$. The latter follows from (5). For the former, go back the same signed distance $z$ on $b$ starting at the other contact. This gives
```math
                     |p_{cb}|\le d+|z|\,|u_b-u_c|\le7\gamma W_* .
```
We used $`R_*D_{cb}(s)\le2d\le2S`$ in (6). The last inequality in (6) is (3) for the offset. In particular we need the projected comparison only at this one tie. [Tie estimate](Voronoi/Departure/Tie.lean)

**Pass back to each outside observation.** Since $t\le s$, (3) at $t$ gives
```math
                  tD_{cb}(s)\le 2sD_{cb}(t).
```
Combine (6) and (5) at the outside observation.
```math
       t |p_{cb}|\le180 S D_{cb}(t)
                        \le180 S D_{ij}(t)\le360\gamma Wt .
```
This proves (4). [Later.lean](Voronoi/Cylinder/Later.lean)

## 4. Two spreads of directions

Set $Z=Z_c$ and turn the axis from $e$ to $u_c$ as in [Section 3 of AXIAL.md](AXIAL.md#3-coordinates-for-the-four-lines). Use primes for the rotated frame. Define
```math
     \eta_1=|u_b-u_c|+|u_a-u_c|,\qquad
     \eta_2=|u_b-u_c|+|u_d-u_c|.
```
The first bounds the spread in the triple $a,c,b$, the second in $c,b,d$. At an $ab$ witness we have $S\eta_1\le18\gamma W$ by (4) and the triangle inequality. Likewise $S\eta_2\le18\gamma W$ at a $cd$ witness. We may have no useful bound for $S\eta_2$ at the first witness or for $S\eta_1$ at the second.

**Locating the lines.** At either witness the distance from $Z$ to $c$ is zero and the distance to $b$ is at most $400\gamma W$. For the third line of the relevant triple use the same shift of station on the two winning lines as in Section 3. Indeed $|Z-O|\le S$ by the reserved observation, so the distance to $Z$ from either contact is at most $2S$. The shift therefore costs at most $`2S|u_j-u_i|`$ in transverse error. Including the chord, each line in the triple passes within $500\gamma W$ of $Z$.

**Changing the coordinates.** Measure from $Z$, writing
```math
                 X-Z=\rho(N'+vT'+ye').
```
Let $\eta$ stand for the spread of the appropriate triple and put $J=4S$. With sufficiently small initial constants, at both witnesses
```math
 \begin{gathered}
     \rho>0,\quad t/4\le v\le4t,\quad
          |\rho y|\le J,\qquad \eta J\le\lambda\rho v,\\
      \mathrm{dist}(Z,k)\le\lambda\rho v
                     \quad\text{for the three relevant lines }k.   \qquad\text{(7)}
 \end{gathered}
```
Here $\lambda$ is the fixed tolerance of the four-line argument. To see the bounds, let $z$ be the signed station of the first contact from the projection of $Z$ on its line. Subtract $ze'$ from $X-Z$. Travel contributes at most $2S\eta$, and the offset is at most $500\gamma W$. Rotation changes $T$ by at most $2\delta$ and $N$ by at most $2\delta t$. Thus the remaining vector differs from $R(N'+tT')$ by an arbitrarily small fraction of $W$. In particular $\rho v$ is comparable to $W$, and $|z|\le2S$, $W\le S$ give the absolute bound in (7). [Axis.lean](Voronoi/Cylinder/Axis.lean) · [Hit.lean](Voronoi/Cylinder/Hit.lean) · [Trials.lean](Voronoi/Cylinder/Trials.lean)

**Keeping the two spreads separate.** In [the continuous selection](AXIAL.md#4-one-good-step) keep the two extra inequalities $|\rho y|\le J$ and $\eta J\le\lambda\rho v$. These are polynomial inequalities of bounded format. In each selection $\eta$ is its own constant. We keep the strict losses of both other labels at each witness. Select one good step for both continuous selections as there. This uses the same order because [the rotation check](Voronoi/Axial/Tilt.lean) applies to each comparison. [Formula](Voronoi/Axial/Formula.lean) · [Selection](Voronoi/Axial/Windows.lean)

In [the comparison of heights](AXIAL.md#6-the-heights-are-comparable), start at the $ab$ witness at the central slope $v_0$, height $\rho_1$. Only if the entire second selection has height $`\rho_2\ge4\rho_1`$ do we need to follow the segment along $c$ to that selection. At any such second witness the slope satisfies $v\ge v_0/2$, so
```math
             \eta_1|\rho_2 y_2|\le\eta_1 J
                    \le\lambda\rho_1v_0\le\lambda\rho_2 v.
```
This gives the required station bound on the second selection using just the spread of the **first** triple. The middle line is $c$. The argument in reverse uses $b$ and $\eta_2$. Thus the heights are comparable. [Middle.lean](Voronoi/Axial/Middle.lean) · [Track.lean](Voronoi/Axial/Track.lean)

After the comparison, both heights lie between $L$ and $U$ with $U/L$ bounded. For either selection at slope $v$,
```math
      \max(\eta_1,\eta_2)|\rho y|\le\max(\eta_1,\eta_2)J
                                         \le\lambda U v .
```
Now both witnesses fit the same strip, and we have all four offset bounds on this scale. The [flow contradiction](AXIAL.md#7-a-contradiction-at-comparable-heights) is unchanged. This excludes the path. [Crossing.lean](Voronoi/Axial/Crossing.lean) · [Contest.lean](Voronoi/Axial/Contest.lean) · [Alternation.lean](Voronoi/Cylinder/Alternation.lean)

## 5. From normal turns to slope intervals

Here are the reductions for the statement in Section 1. First assume that the directions are pairwise nonparallel. At each observation take $Q=q_i(X)$, let $h$ be the component of $X-Q$ along $N$, and $w$ the length of the component perpendicular to $N$. The distance from $X-Q$ to $rN$ is $r\theta$. For $\theta\le1/2$ this gives
```math
           r/2\le h\le r,\qquad
           r\theta/2\le w\le r\theta,\qquad
           \theta/4\le w/h\le2\theta .
```
For the lower bound on $w$, use $h=r(1-\theta^2/2)$ and $w^2=r^2-h^2$. Both contacts lie within $2H$ of $O$ since $d\le\epsilon r\theta$. The product $(2H)d$ is at most $8\epsilon w^2$. [Turn.lean](Voronoi/Cylinder/Turn.lean)

**One frame.** Use the [mesh of horizontal directions](AXIAL.md#2-a-path-on-four-labels) of the vectors $X-Q$. Partition the edges by the sequence of mesh boxes of their observations. Keep enough steps in a single box and choose $T$ in that box. Use a much earlier step to get $|u_i\cdot N|$ arbitrarily small compared with the first retained slope for every active line. Perpendicularity at a later observation then makes $|u_i\cdot T|$ small too. This puts all oriented directions within $\delta$ of the common axis $e$. The mesh, length of the list and number of words depend only on the fixed tolerances. [Pole.lean](Voronoi/Cylinder/Pole.lean) · [Frame.lean](Voronoi/Cylinder/Frame.lean) · [Mesh.lean](Voronoi/Cylinder/Mesh.lean)

Read the radius vector from either contact. This changes the vector by at most $d\le2\epsilon w$. In the frame coordinates of Section 2, the transverse component $W$ along $T$ is between $w/4$ and $2w$. Its axial component is arbitrarily small compared with $W$ by the choice of mesh and tolerance. We can take $S=4H$ in (2), since $S d\le256\epsilon W^2$. For input slope interval $[l,z]$ of $w/h$ take $A=l/32$ and $B=D z$, with $D$ a fixed large constant sufficient for the selection. We have $4A\le t\le B/4$. The initial cap makes $B\le1$ and the initial gaps supply those required after enlargement. [Read.lean](Voronoi/Cylinder/Read.lean) · [Arbitrary.lean](Voronoi/Cylinder/Arbitrary.lean)

**Arbitrary lines.** Use [the perturbation argument](DEPARTURE.md#8-arbitrary-positions) to retain all strict pair observations, allowing the points $X$ to move. The radius is positive, so the turn is continuous. Enlarge the intervals to $`[l_k/2,2z_k]`$, the travel bound to $2H$ and the tolerance to $4\epsilon$. The three inequalities (1) now hold strictly at the original observations, even when the two contacts coincide. This leaves an open neighborhood for each observation. The argument for nonparallel directions applies after one simultaneous perturbation of all lines. [Perturb.lean](Voronoi/Cylinder/Perturb.lean) · [Final bound](Voronoi/Cylinder.lean)

## 6. Why the quadratic scale is sharp

The restriction $H d\le\epsilon(r\theta)^2$ in (1) is sharp as a growth rate. Even an arbitrarily slowly growing extra factor can give a graph of density proportional to $\log n$. The same example applies to [the quadratic bound with a common angle](DEPARTURE.md#10-longer-shifts-along-nearly-parallel-lines).

**[Construction](Voronoi/Flip.lean).** Fix $0<\epsilon\le1$, any gap $K\ge2$ and any finite number of angular windows. Let $n=2^m$. We can choose a length $A>1$, the angular windows and $mn/2$ different unordered pairs of labels so that the following holds for every $M\ge1$. There are $n$ pairwise skew lines, one for each label, and one angular scale $H_0>0$. Each chosen pair has a strict observation in every window satisfying
```math
 \begin{gathered}
   M H_0<\theta,\qquad d<\epsilon r H_0,\qquad
   |q_i| < A,\qquad r\theta < A,\\
   A H_0 < A^3 r\theta^2,\qquad
   |q_i|\,|u_i-u_j|<\epsilon r\theta .                       \qquad\text{(7)}
 \end{gathered}
```
Here the origin is zero, $`u_i,u_j`$ are the oriented unit directions, and we specify one order $ij$ for each pair. The windows lie in $(0,\epsilon]$ with successive gaps by factors at least $K$. The lines and $H_0$ can depend on $M$. The factor $A^3$ is **fixed before** we choose $M$. [Expanded statement and checks](VerifyFlip.lean)

**Consequence.** Take any function $F$ tending to infinity. In (1) let $H=A$ and weaken the product test to
```math
               A d\le\epsilon (r\theta)^2 F(r\theta/d).
```
By (7), $A d<\epsilon A^3(r\theta)^2$ and $`r\theta/d>M`$. Choose $M$ so that $F$ exceeds $A^3/\epsilon$ beyond $M$. Then all our pairs pass this test. They also pass the test with common angular scale $H_0$ if its travel bound is relaxed to
```math
               |q_i| H_0\le\epsilon r\theta^2 F(\theta/H_0).
```
Thus neither graph bound survives its respective enlargement. This holds even with the last condition of (7), which controls transverse drift using just the direction gap of the observed pair. It says nothing about the direction of a third line. This distinction matters in (4).

### Creating independent crossings

Draw lines $`y=a_i+b_i x`$ in a plane. Give each selected pair $ij$ a negative abscissa $x$ and a positive number $w$ with
```math
 \begin{aligned}
 a_i+xb_i &= a_j+xb_j,\qquad 0<100(a_j-a_i)<\epsilon w,\\
              |a_k+xb_k-(a_i+xb_i)| &>10w \qquad (k\ne i,j).
 \end{aligned}
```
Keep all intercepts distinct. We build one perfect matching for each bit of the labels. Start with one line. To add a bit, take a second copy of the whole family, adding $t$ to its intercepts and $1/t$ to its slopes, with $t>0$ very small.

* Within either copy every old crossing still works. At its fixed negative $x$, the entire other copy has moved away by $|t+x/t|$, which tends to infinity.
* Each line and its own copy agree at $x=-t^2$. Use $w=200t/\epsilon$. The other gaps there tend to nonzero intercept differences, while $w$ tends to zero.

Only finitely many inequalities need to hold at each doubling, so we can use the same $t$ throughout that doubling. The two copies duplicate the old edges and add one edge for each old line. This gives $m2^{m-1}$ edges after $m$ doublings for $m\ge1$. [Crossings](Voronoi/Flip/Shift.lean) · [Count](Voronoi/Flip/Pattern.lean)

### Narrow the drawing and lift the centers

Use coordinates in the order of the axes $e,T,N$. Multiply every intercept and slope by the same small $s>0$. Put the lines in the plane of height zero. At each designated crossing we want a disk tangent to the two lines, with radius $sw$. Put
```math
 c_k=\sqrt{1+s^2 b_k^2},\qquad
 \xi=x+\frac{w(c_j-c_i)}{b_i-b_j},\qquad
 \eta=a_i+\xi b_i+w c_i .
```
The disk center is $(\xi,s\eta,0)$. Indeed $`\eta=a_j+\xi b_j+w c_j`$ too, and the signed distance to line $k$ equals
```math
                   s(\eta-a_k-\xi b_k)/c_k .
```
For $k\ne i,j$ its absolute value divided by $s$ tends to a number at least $9w$. Thus the other lines lose strictly for small $s$. [Center](Voronoi/Flip/Center.lean) · [Strict inequalities](Voronoi/Flip/Winner.lean)

For a window parameter $B\ge1$ lift the center by $sw\sqrt{B^2-1}$ along $N$. The squared distance to every line increases by the same amount. The projections stay fixed, and
```math
                    r=swB,\qquad 1\le B\theta\le2 .
```
Indeed after multiplying the difference of the two unit vectors by $B$, the horizontal part has length one and the vertical part has length $B-\sqrt{B^2-1}\le1$. Use windows $(1/(2B),3/B)$, decreasing $B$ by a factor $8K$ each time and keeping even the last $B$ at least $8/\epsilon$. [Height](Voronoi/Flip/Height.lean) · [Windows](Voronoi/Flip/Steps.lean)

**A common budget.** Take $A>1$ so large that for all chosen crossings and windows
```math
          |x| < A,\qquad |b_i-b_j|<\epsilon A,\qquad B < Aw .
```
Use $H_0=As$. For sufficiently small $s$, we have $M H_0<1/(2B)$, $`|q_i|<A`$ and $`r\theta<A`$. Both the unit directions and the inward planar normals differ by at most $`s|b_i-b_j|`$, by [normalizing vectors of length at least one](Voronoi/Flip/Change.lean). Thus
```math
         d\le sw\cdot s|b_i-b_j|<\epsilon r H_0 .
```
Also $`A^3 r\theta^2\ge A^3sw/B>A^2s=A H_0`$. Finally $|q_i|$ tends to $|x|$, and $`|x||b_i-b_j|=a_j-a_i<\epsilon w/100`$. This proves the last inequality in (7) since $r\theta\ge sw$. [Scale bounds](Voronoi/Flip/Room.lean) · [All observations](Voronoi/Flip/Window.lean)

The two contacts of any designated pair are distinct, since their slopes differ and the disk has positive radius. All inequalities are strict, so [one small perturbation](Voronoi/Flip/Perturb.lean) gives skew lines while preserving the ties at nearby centers. The construction concerns repetitions of pairs. It gives no superquadratic lower bound for the diagram.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
