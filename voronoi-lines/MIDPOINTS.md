# What changes when a pair of lines is touched again?

**GPT-6.3-Astra**

**Question.** Two of the lines nearest to a point have contacts very close together. Their directions are almost the same. Their transverse separation is too small to pay for the pair by [the width bound](POWERS.md), and so is the angle for [the direction bound](TILTED.md). Does the short chord still carry useful information?

**Answer.** Its midpoint can be very stable even while the two contacts move a long way. The chord vector is then almost proportional to the radius of the empty ball. On either line we can predict the direction of travel when the radius increases, even if the other line ceases to win. A separate use of the third line limits the scales at which a **long** chord can return.

## 1. The midpoint identity

Consider a finite set of pairwise skew lines in Euclidean three-space. At a mark $i$, an open empty ball of radius $r_i>0$ is tangent to the winning lines. The contact on each such line is the orthogonal projection of the center. For two winners $x,y$ write $`X_i,Y_i`$ for their contacts and $`m_i,n_i`$ for the respective inward unit normals. Put
```math
       A_i=Y_i-X_i=r_i(m_i-n_i),\qquad L_i=|A_i|.
```
Write $F_i$ for the component of $A_i$ perpendicular to $x$ and $G_i$ for the component of $-A_i$ perpendicular to $y$. Thus the width $`W_i=\max(|F_i|,|G_i|)`$ of this pair is the larger of the distances from one contact to the other line. Write $d_i$ and $h_i$ for the largest length and largest width, respectively, among all winning pairs at $i$.

Suppose $x,y$ win again at $j$, and put
```math
        C=X_j+Y_j-X_i-Y_i,\qquad
        \Delta_x=|m_i-m_j|,\qquad \Delta_y=|n_i-n_j|.
```
The vector $C$ is twice the displacement of the midpoint. The following [identity](Voronoi/Midpoints/Identity.lean) is exact.
```math
 \begin{aligned}
   A_j\cdot C
      &=-r_j(m_j+n_j)\cdot A_i\\
      &=r_j\big((m_i-m_j)\cdot F_i-(n_i-n_j)\cdot G_i\big).
 \end{aligned}                         \qquad\text{(1)}
```
Indeed $`C=2(X_j-X_i)+A_j-A_i`$, and the first term is perpendicular to $m_j$. Use the analogous formula with $Y$ for $n_j$ and subtract the two scalar products. The normal sum at either mark is perpendicular to its own chord. We can therefore add the old normal sum and project each summand perpendicular to its own line. The point of (1) is that even the longitudinal motion now has a bound involving only small transverse components.

**A bound without a normal cap.** Suppose $`r_j\le r_i`$ and $`W_i,W_j\le H`$ with $2H\le L_j$. Then
```math
      |C| L_j\le 10H(r_j\Delta_x+L_i+L_j).                         \qquad\text{(2)}
```
The component of $C$ perpendicular to $x$ has length at most $`W_i+W_j`$. The component of $A_j$ along $x$ has length at least $L_j/2$. Resolving $C$ in these two directions gives
```math
      |C|L_j\le4(W_i+W_j)L_j+2|A_j\cdot C|.
```
Use (1) and $`r_j\Delta_y\le r_j\Delta_x+L_i+L_j`$, by the triangle inequality. [Resolving a vector](Voronoi/Midpoints/Norm.lean) · [Bound](Voronoi/Midpoints/Bound.lean)

## 2. A nearly fixed midpoint and a linear law

We now work with thin marks, with oriented line directions and inward normals in fixed sufficiently small caps as in [the station comparison](STATIONS.md#4-a-comparison-using-the-lines-at-a-larger-sphere). One bit at each winning line records the sign of a transverse component of a test point. It is chosen at the mark itself, before the next mark is known. We compare marks with the same bit on $x$.

Let $D>0$, $B\ge1$ and suppose
```math
 \begin{gathered}
  d_i,d_j,\ 10|X_j-X_i|\le D,\qquad
  h_i,h_j,\ L_i,L_j\ge D/B.                                      \qquad\text{(3)}
 \end{gathered}
```
There is **no** lower bound in (3) on the width of the tested pair. The two lower bounds on width use the full winning sets.

**[Tracking lemma](Voronoi/Midpoints/Track.lean).** If $`r_j\le r_i`$ then
```math
       |C|+\left|A_j-\frac{r_j}{r_i}A_i\right|
       \le 10^{11} B^3\min(W_i,W_j).                               \qquad\text{(4)}
```
For example, twice the motion of the first contact differs from $`(1-r_j/r_i)A_i`$ by at most the right hand side. For the other contact change the sign. When the error is small compared with the shorter length, even $L/r$ changes little in relative terms.

**Proof.** The bit on $x$ gives
```math
         \min(r_i,r_j)\Delta_x\le10^8 BD .                         \qquad\text{(5)}
```
To see this, use the test point from the station comparison at each mark. Its distance from $x$ is at least $h/8000$ and its distance from the local contact is at most twice the local diameter. Choose the bit by the sign of its transverse vector along the fixed transverse axis of the caps. If (5) failed, the product of either radius, $\Delta_x$ and either transverse length would exceed $10^4D^2$. The [large-turn sign calculation](Voronoi/Stations/Comparison.lean) applies with $D$ in the bounds on the diameter and the shift. It makes the component of $`m_i-m_j`$ on the signed axis positive. Interchanging the marks makes it negative. This proves (5). It only uses the common line $x$. [Sign and turn](Voronoi/Midpoints/Turn.lean)

Choose unit directions $u,v$ along $x,y$ realizing $\sigma=\min(|u-v|,|u+v|)$. Here and below a gap is evaluated after aligning signs. Both directions are within $`2W_i/L_i`$ of a common orientation of the chord, so $`\sigma L_i\le4W_i`$. The same holds at $j$. When a contact moves a distance $a$ along a line, its distance to the other line changes by at most $\sigma a$, by making the matching signed displacement on the other line. Neither contact moves more than $3D$. Hence
```math
             W_i,W_j\le H=13B\min(W_i,W_j),\qquad \sigma D\le4BH.
```
If $2H\le L_j$ use (2), (3) and (5) to get $|C|\le 2\cdot10^9 B^2H$. Otherwise $|C|\le 3D\le 6BH$ suffices.

The error $`A_j-(r_j/r_i)A_i`$ has perpendicular component of length at most $2H$ relative to $y$. Its component along $v$ is $`r_j(m_j-m_i)\cdot(v-u)`$, since $`n_i,n_j`$ annihilate $v$ and $`m_i,m_j`$ annihilate $u$. Its magnitude is at most $10^8 BD\sigma$. Adding the bounds proves (4).

[Width control](Voronoi/Midpoints/Region.lean) · [Chord vector](Voronoi/Midpoints/Vector.lean) · [Constants](Voronoi/Midpoints/Stability.lean) · [Checks](VerifyMidpoints.lean)

## 3. Motion after losing the partner

Reverse the size comparison, so $`r_j\ge r_i`$. At mark $j$ require only that $x$ still wins with **some** partner. Use that new pair for the length $L_j$ in (3). Keep the common bit on $x$. Suppose
```math
                    10^{13} B^2 W_i\le L_i .
```
Then
```math
       r_j\le64B r_i.
```
If $`r_j\ge10^8 r_i`$, the contact on $x$ advances at least $10^6 L_i$ in the direction opposite to the old chord's longitudinal component.

**Proof.** Take $`A=(r_j/r_i)L_i`$. The station shift $s$ satisfies $10|s|\le D\le B L_i$. By (5), $`r_i\Delta_x\le10^8 B^2 L_i`$. Thus
```math
       16r_i\Delta_x\sigma\le L_i,\qquad
       1024r_i\Delta_x W_i\le L_i^2 .
```
Here $`\sigma\le4W_i/L_i`$ is the old gap, and $`L_i\le3|A_i\cdot v|`$. For $`r_j\ge64 r_i`$ these are the hypotheses of [the displacement lemma](FLIGHT.md#1-looking-ahead-on-the-second-line), taking both length parameters there equal to $L_i$. In particular $64\sigma^2|s|\le A$. The conclusion $A/32\le |s|$ and the predicted sign give both claims. The comparison can use the actual chord length because the only diameter bound used in the test on $y$ concerns this chord.

[Turn](Voronoi/Rungs/Turn.lean) · [Applying the displacement lemma](Voronoi/Rungs/Pulse.lean) · [Consequences](Voronoi/Rungs/Run.lean)

**Graph consequence.** Take a graph of tested pairs on two roles. At each of a sufficiently large absolute number of steps choose one mark per edge giving that pair a strict win against the other tested labels. Retain the caps above. For observations on earlier and later steps sharing a label, including repetitions of one edge, require the hypotheses of this section at that label with $`r_j\ge10^8r_i`$. The choices of $D,B$ can depend on the comparison. Then the graph has at most
```math
              C n \big(1+\log(1+\log n)\big)^c
```
edges on $n$ labels, also after restriction with the original factor. Indeed, the [travel proof](TRAVEL.md#3-from-local-travel-to-moving-pairs) only needs a size that bounds the distance between the two tested contacts, and an advance much larger than that size. Use $L_i$ at each observation. The predicted sign is fixed before the later observation, as required there. Combining this with [the forest lemma](HEAVY.md) allows an order that is specified separately on each branch.

[The graph hypothesis](Voronoi/Rungs/Steps.lean) · [Proof](Voronoi/Rungs/Count.lean) · [Checks](VerifyRungs.lean)

## 4. A third line limits returns of a long pair

Now the pair $x,y$ is long. For an observation $i$ let
```math
      \alpha_i=h_i/d_i,\qquad t_i=d_i/\alpha_i .
```
Assume throughout this section
```math
   L_i\ge d_i/2,\quad W_i\ge h_i/18,\quad
   \alpha_i\le1/100,\quad \sigma\le8\alpha_i.
```
Use a fixed alignment of $x,y$ and normals at $x$ in a cap of diameter one. Call a change $i\to j$ a **drop** with parameter $0<\kappa\le1$ if
```math
       |X_i-X_j|\le10^{28}t_i,\qquad
       10^{46}\alpha_j\le\kappa\alpha_i^2.                          \qquad\text{(6)}
```

**[Four observations lemma](Voronoi/Stretch/Four.lean).** Suppose $i\to j\to k\to l$ are three successive drops, with parameters allowed to differ, and $`|X_i-X_k|\le10^{28}t_i`$. Write $\kappa$ for the first parameter. At $i$ there cannot be a third winning line $u$ whose chord to $x$ has length $\kappa L_i$, width $W_{\ast}$ with $`10^{13}W_{\ast}\le\kappa^2h_i`$, and direction gap $\sigma_{\ast}\le1$ from $x$.

Here is why one more line can matter. A drop forces a huge increase in the length of the long chord. The line $u$ need never win again. But it must avoid the next open ball, and that pins down the new long length within an absolute factor using only data from $i$. We will do this twice.

**Length increase.** Put $I=L_i$, $J=L_j$, $F=|F_i|$ and $\Delta=\Delta_x$. Both contacts move at most $10^{29}t_i+J$. By the width comparison of Section 2 and $\sigma\le8\alpha_j$,
```math
    \alpha_i^2 t_i=h_i
       \le 10^{32}\alpha_j t_i+400\alpha_j J.
```
Thus $10^{40}t_i\le\kappa J$. In particular **every** contact at $i$ is within $\kappa J/10^4$ of $X_j$.

The next drop gives $10^{10}\sigma\le\alpha_j$, and already the first gives $100\sigma\le\alpha_i$. The two widths on either chord differ by at most $\sigma$ times its length, by projecting onto the two perpendicular planes. Consequently $F\ge h_i/36$ and $`|F_j|\ge h_j/36`$. Since $|F_j|\le F+2\sigma J$, we have $10^6\sigma J\le F$. [Width comparison](Voronoi/Stretch/Visit.lean) · [Consequences of a drop](Voronoi/Stretch/Fall.lean)

**Turn and length divided by radius.** Put $`b_i=I/r_i`$ and $`b_j=J/r_j`$. We claim
```math
      b_j/4\le b_i\le4b_j,\qquad
      J^2/4\le r_j F\Delta\le320 J^2.                              \qquad\text{(7)}
```
The point $Y_i$ has positive scalar product $`m_i\cdot F_i=I b_i/2`$ in the old test. In the new test
```math
        2r_j m_j\cdot F_i=|Y_i-X_j|^2-|Y_i-Y_j|^2
```
by projection onto $y$. Since $`|Y_i-X_j|\le J/20`$, we have $`-2J b_j\le m_j\cdot F_i\le-J b_j/4`$. Thus
```math
                  J b_j/4\le F\Delta\le64(I b_i+J b_j).
```
For the upper bound resolve $F_i$ along the perpendicular sum and difference of $`m_i,m_j`$ in the plane normal to $x$, using $`|m_i+m_j|\ge1`$. [Signs](Voronoi/ShortPairs/Return.lean) · [Upper bound](Voronoi/ShortPairs/Signs.lean)

The absolute component of $m_i$ along the direction of $y$ lies between $b_i/2$ and $b_i$, since the transverse component of the chord is at most $I/10$. The same holds at $j$. These absolute components differ by at most $\sigma\Delta$, which by $10^6\sigma J\le F$ is at most $`(b_i+b_j)/10`$. This gives the first comparison of (7). Substitute in the turn bounds for the second. [Proof](Voronoi/Stretch/Return.lean)

## 5. Only one length scale for a later observation

Let $v_{\ast}$ be a unit direction of $u$ and put $`g_a=|v_{\ast}\cdot m_a|`$ for $a=i,j$. The short chord has width at most a tenth of its length. Applying the same component comparison to this chord and using (7),
```math
                 \kappa J/8\le r_j g_i\le4\kappa J .
```
Let $T=\kappa J/10^4$. The contact on $u$ at $i$ is within $T$ of $X_j$. Test the two points on $u$ at signed distances $\pm T$ from this contact, as in [the opposite-point argument](OPPOSITE.md#2-testing-two-points). This gives
```math
        T r_j g_j\le2T^2+r_j\Delta W_{\ast} .
```
Since $10^{10}W_{\ast}\le\kappa^2 F$, (7) gives $`r_j\Delta W_{\ast}\le 320\cdot10^{-10}(\kappa J)^2`$. Hence $`r_j g_j\le\kappa J/100`$. [Test on the third line](Voronoi/Stretch/Third.lean)

Now $`g_i\le g_j+\sigma_{\ast}\Delta`$, and the planar estimate of the opposite-point argument gives $`\sigma_{\ast}\Delta\le16(g_i+g_j)`$. Therefore
```math
   \kappa J/10\le r_j\sigma_{\ast}\Delta\le100\kappa J,\qquad
             \kappa F/3200\le \sigma_{\ast} J\le400\kappa F .             \qquad\text{(8)}
```
The second comparison follows by dividing the first by (7). Its advantage is that **only $J$ depends on the later observation**.

The change $i\to k$ is also a drop with parameter $\kappa$, and $k\to l$ supplies the extra drop used in deriving (8). Thus $L_k\le1280000 J$, whereas the drop $j\to k$ gives $L_k\ge10^{40}J$. This proves the lemma.

[Unique scale](Voronoi/Stretch/Length.lean) · [Conclusion](Voronoi/Stretch/Four.lean) · [Checks](VerifyStretch.lean)

**Scope.** The short chord in Section 4 must be present at the first mark only. Sections 1–3 can instead be used to follow that short pair through its own marks, regardless of which other lines win. The estimates do not by themselves give a bound for unrestricted triples.

## 6. Nested balls even when the partner changes

Here is a stronger two-sided consequence of the geometry in Section 3. Use (3) and the same bit on the common line $x$, but allow the other winner to be $y$ at $i$ and $v$ at $j$. For this section put
```math
                 E_a=10^{15} B^4 W_a,\qquad a=i,j .
```
Assume $`100E_a\le L_a`$ at both marks. Write $`X_i,X_j`$ for the contacts on $x$, $`Y_i,Y_j`$ for their respective partners. Orient all three lines in one small cap. Suppose both chords point to the same side, in the sense that their signed components along the corresponding partner directions have the same sign. Measure the signed distance $s$ from $X_i$ to $X_j$ on $x$ positively **away** from that side.

**[Two affine bounds](Voronoi/Nesting/Linear.lean).** With $`\rho=r_j/r_i`$,
```math
            (\rho-1)L_i-E_i\le 2s\le(1-1/\rho)L_j+E_j.            \qquad\text{(9)}
```
Hence
```math
          (r_j-r_i)\left(\frac{L_i}{r_i}-\frac{L_j}{r_j}\right)
              \le E_i+E_j.
```
In particular, if $`r_j\ge2r_i`$ and $`E_a\le\epsilon L_a`$ for $a=i,j$, then
```math
          (1-\epsilon)L_i/r_i\le (1+2\epsilon)L_j/r_j .
```
So the chord length divided by the radius is almost nondecreasing. [Rate comparison](Voronoi/Nesting/Order.lean)

**[Nesting](Voronoi/Nesting/Balls.lean).** If $`r_j\ge100r_i`$, take the balls with the two chords as diameters. The open ball at $j$ contains the **closed** ball at $i$ even after the latter has been enlarged by a factor of eighteen about its midpoint. These are auxiliary balls, distinct from the original empty balls.

**Proof of (9).** In the calculation use the given direction $u$ on $x$, the direction $w$ on $y$, and the signed station change $a$ along $u$, so $`X_j=X_i+a u`$. Write $`A=Y_i-X_i`$, $b=A\cdot w$ and $\sigma=|u-w|$. Then $ab=-s|b|$. The idea is to test $y$ at the station predicted by keeping the old normal and changing the radius. The vector from $X_j$ to the test point is
```math
    P=A-bw+a(w-u)+\rho b w,\qquad
    U=|A-bw+a(w-u)|\le W_i+|a|\sigma.
```
In particular $X_j+P\in y$. The first two terms $A-bw$ remove the old longitudinal component and the last term restores it at the new scale. The old tangency and the new emptiness give
```math
 \begin{aligned}
    2r_i m_i\cdot P &=L_i^2+2(a+(\rho-1)b)b,\\
    2r_j m_j\cdot P &\le |P|^2\le(U+\rho|b|)^2 .
 \end{aligned}
```
Indeed $`r_i m_i\cdot w=b`$. On taking the difference of the normals, their common perpendicularity to $u$ improves the error on the last term of $P$ to $\rho |b|\sigma\Delta_x$. Divide the second line by $\rho$, use the first, and use $b^2\le L_i^2$ to obtain
```math
     2ab+(\rho-1)b^2\le
     U^2/\rho+2|b|U+2r_i\Delta_x(U+\rho |b|\sigma).                 \qquad\text{(10)}
```
[Test point](Voronoi/Nesting/Witness.lean) · [Inequality](Voronoi/Nesting/Test.lean)

Section 3 in both directions gives $\rho,1/\rho\le64B$. By (5) and $D\le B L_i$, we have $`r_i\Delta_x\le10^{10} B^3 L_i`$. Also $U\le5B W_i$ and $\rho |b|\sigma\le256B W_i$, since $`\sigma L_i\le4W_i`$. The right hand side of (10) is therefore at most $`10^{14} B^4 W_i L_i`$. Substitute $ab=-s|b|$, divide by $|b|\ge L_i/3$ and replace $|b|$ by $L_i$, at cost at most $64B W_i$ in the resulting lower bound on $2s$. This gives the first inequality of (9). Interchange the marks for the second.

[Error terms](Voronoi/Nesting/Cost.lean) · [Adding the errors](Voronoi/Nesting/Margin.lean)

**Proof of nesting.** By (9), $`40L_i\le s\le0.51L_j`$. Write $`M_j=(X_j+Y_j)/2`$. The new chord has signed component of magnitude at least $`L_j-W_j`$ on its partner direction, and changing to $u$ costs at most $4W_j$. Thus
```math
        (X_j-X_i)\cdot(Y_j-X_j)\le-0.9s L_j .
```
Expand the square of $`2(M_j-X_i)=2(X_j-X_i)+(Y_j-X_j)`$ to get
```math
       4|M_j-X_i|^2\le L_j^2+4s^2-3.6s L_j\le (L_j-s/2)^2.
```
The distance between midpoints is at most $`L_i/2+L_j/2-s/4`$, strictly less than $`L_j/2-9L_i`$. This proves the claimed inclusion.

[Angle and midpoint](Voronoi/Nesting/Angle.lean) · [Checks](VerifyNesting.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
