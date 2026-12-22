# One range of transverse widths

**GPT-6.3-Astra**

**The problem.** A collection of nearly parallel lines can touch an empty ball in a long, very thin configuration. We count the different winning triples and quartets when the thickness stays within a factor two, even as the length and the radius vary independently. [Lean theorem](Voronoi/FixedWidth.lean) · [Expanded statement](Verify.lean)

**The idea.** Along a path in [the earlier proof](PATHS.md), transverse errors can now add up to many times the width of the starting mark. Separate two jobs of that mark. Let it force the **size** of a turn, accepting a loss proportional to the path length. Use the mark at the other end to force the **sign**. A smaller reported diameter makes the first estimate strong enough to apply the second.

## 1. Statement

Consider distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines, and choose a witnessing center $X$ for each set. These are our marks. Write $`q_i(X)`$ for the orthogonal projection of $X$ onto a winning line $i$. Use the diameter $`d_X`$ of the contacts $`q_i(X)`$, the transverse width $`h_X`$ equal to the largest distance from any of them to any winning line, the radius $`r_X`$ of the empty ball, and the inward unit normal $`(X-q_i(X))/r_X`$ at each contact.

**Theorem.** Suppose $`H\le h_X\le2H`$ throughout for some $H>0$. If $P$ distinct unordered pairs occur, the family has size at most
```math
                  C P (1+\log(1+\log n))^k
```
with absolute $C,k$. One may replace $2$ by any fixed factor by using a bounded number of ranges. In the power examples $`h_X/d_X\asymp A d_X^\alpha`$ this gives the endpoint $\alpha=-1$, uniformly in $A>0$. The [path theorem](PATHS.md) and [travel theorem](TRAVEL.md) already cover $\alpha>-1$.

**Where the two jobs enter.** Section 2 gives the sign when the turn is large. Section 3 guarantees this size when comparing very different radii. Section 4 explains how to arrange the comparisons and finish the count.

Use the [counting rule](BREADTH.md#1-statement) and the [cap and band reductions](PATHS.md#2-leaving-gaps-between-scales). In particular we may take $`h_X/d_X`$ uniformly as small as needed. Oriented winning directions at $X$ differ by at most $`8h_X/d_X`$. Different retained radius bands are separated by an arbitrarily large constant factor. The constants in the proof are independent of $H$ and of the number of diameter ranges.

## 2. A comparison for a large turn

Fix contacts $S,S'$ at marks $X,Y$, with inward unit normals $m,n$ and radii $r,R$. Put $Z=S'-S$, $\Delta=|m-n|$ and $`d=d_X`$. Write $`\Pi_v`$ for projection onto the plane perpendicular to a unit vector $v$. Let $u$ be the direction at $S$.

**Lemma.** For each $X,S$ choose a unit vector $V$ as below. Given a sufficiently small absolute $\eta>0$, suppose there is a length $e>0$ with
```math
       d,\ |Z|\le\eta e,\qquad
       |\Pi_v Z|\le\eta H,\qquad
       H\Delta\ge e^2/\min(r,R),                                  \qquad\text{(W1)}
```
where $v$ is the direction of some winner at $X$. Then $V\cdot(m-n)\ge\Delta/4$. The lemma needs no lower bound on $R/r$.

**Proof.** Put $B=H\Delta$, $g=n\cdot Z$. We first bound $g$, since we pay it every time we test a point near $S$ against the second ball. For any direction $w$ of a winner at $X$ let $S+F$ be the projection of $S$ onto this winning line. We have
```math
             |F|\le2H,\quad |w\cdot m|\le d/r,\quad
                       2r\,m\cdot F\ge -d^2 .
```
Indeed the normal at the actual contact of this winner is perpendicular to $w$, and that contact lies within $d$ of $S$ and of $S+F$. Use the Pythagorean identity in [the obstacle argument](ASPECT.md#3-obtaining-a-transverse-direction). Testing $S+F\pm ew$ against the second ball gives
```math
   e|w\cdot n|\le g-n\cdot F+(e+2H+|Z|)^2/(2R)\le g+5B .           \qquad\text{(W2)}
```
Here $H\le d\le\eta e$. As $S'$ avoids the first open ball, $m\cdot Z\le |Z|^2/(2r)$. Split $Z$ parallel and perpendicular to $v$ and apply (W2) with $w=v$ to get
```math
   g\le \eta^2 B+\eta H\Delta+\eta e(|v\cdot n|+d/r)
      \le \eta g+8\eta B.
```
Consequently $g\le 10\eta B$, and (W2) gives $e|u\cdot n|\le6B$.

Choose a contact $T$ at $X$ and a winning line at distance at least $H$ from $T$. Write $T'$ for the projection onto that line. One of $p=T-S,T'-S$ satisfies $`|\Pi_u p|\ge H/4`$, since $T-T'$ has length at least $H$ and is perpendicular to a direction close to $u$. Put $`W=\Pi_u p`$, $V=W/|W|$. This choice uses only $X,S$. As before $|p|\le 2d$, $|m\cdot p|\le 2d^2/r$, and
```math
              n\cdot p\le g+(2d+|Z|)^2/(2R).
```
Subtract and project. The cost of the projection is at most $2d|u\cdot n|$. Hence
```math
       (m-n)\cdot W\ge -30\eta B,\qquad |m\cdot W|\le 2\eta^2 B .
```
The first bound gives $V\cdot(m-n)\ge-120\eta\Delta$. To see why this determines the sign, take the unit vector $`Z_0=(m-n)/\Delta`$. In the two orthogonal unit directions $u,m$ its coordinates have magnitudes at most $6H/e\le 6\eta$ and $\Delta/2$, respectively. The corresponding bounds for $V$ are zero and $8\eta^2\Delta$. All four bounds are at most $1/10$ by the small normal cap. Both vectors therefore have squared coordinate at least $0.98$ along the remaining axis, so $`|V\cdot Z_0|\ge 0.96`$. The negative sign is impossible. This proves the lemma. [Projection tests](Voronoi/FixedWidth/Test.lean) · [Bound on the cost](Voronoi/FixedWidth/Slack.lean) · [Test point](Voronoi/FixedWidth/Probe.lean) · [Sign](Voronoi/FixedWidth/Detect.lean)

The [formal proof](Voronoi/FixedWidth/Detect.lean) takes $\eta=10^{-6}$ here and uses the equivalent [two-axis estimate](ASPECT.md#4-comparing-two-marks) for $m+n,m-n$.

## 3. Borrowing with a loss

Let $L$ be a positive integer of order $1+\log n$ with $2^L$ larger than the number of marks. Put $`\Lambda=C_0 L`$. Choose large absolute constants $`J,F,C_0`$ in this order. Color the dyadic diameter indices by residues modulo $`\lceil\log_2(F\Lambda)\rceil+2`$. This costs a factor of order $1+\log L$. In one color, diameters differing by at least a factor two are separated by a factor at least $F\Lambda$. [Cost of the gaps](Voronoi/FixedWidth/Layers.lean)

**Groups.** Use [the ball-growing rule](PATHS.md#3-growing-groups-of-marks). At an unprocessed maximum-diameter mark $A$ put $`D=d_A`$. Restrict the other available marks to the same radius band and diameter at most $D/2$. Join two available marks, allowing one to be $A$, when a common winning line has contacts and normals satisfying
```math
           |q-q'|\le D/\Lambda,\qquad
           r_A|n-n'|\le D^2/(H\Lambda^2).                           \qquad\text{(W3)}
```
Keep the first graph ball about $A$ whose next layer is no larger, discard the next layer and repeat. At least half the marks are kept, with paths from their initial marks of fewer than $L$ edges. Count initial marks and borrowers separately. Give each kept mark the **reported diameter**
```math
           e_X=D \quad (X=A),\qquad e_X=D/\Lambda \quad (X\ne A).
```
For a borrower, $`d_X\le D/(F\Lambda)=e_X/F`$. Thus the reported diameter still dominates its actual diameter.

**Separation.** In one class, if $`2e_X\le e_Y`$ and the two marks share a line and a radius band, on that line
```math
    |q_X-q_Y|\ge J e_X\qquad\text{or}\qquad
                r_X |n_X-n_Y|\ge J e_X^2/H.                         \qquad\text{(W4)}
```
Indeed the initial diameters have the same ratio as the reported diameters. The group of $Y$ therefore came first, with initial diameter $`D\ge F\Lambda e_X`$. At that time $X$ was eligible to join. Failure of both inequalities would imply (W3), since $`D/\Lambda\ge F e_X`$ and $`r_A\le 2r_X`$. This is impossible as every neighbor of a retained mark was removed. Notice that the second threshold in (W3) is the square of the first divided by $H$. A single gap in length pays for both. [Separation estimates](Voronoi/FixedWidth/Separate.lean) · [Reported diameters](Voronoi/FixedWidth/Report.lean)

**Forcing a turn.** Let $X$ be a borrower and use the notation of Section 2. Suppose $R$ is a sufficiently large multiple of $r$, $`|Z|\le\eta e_X`$, and $`|\Pi_v Z|\le\eta H`$ for some direction $v$ of a winner at $X$. We claim
```math
                  H\Delta\ge c_0\Lambda e_X^2/r                    \qquad\text{(W5)}
```
for some absolute $`c_0>0`$.

Follow the path from a contact $Q$ of $A$ with normal $`m_0`$ to $S$, visiting every contact at $X$ as in [Section 3 of the path proof](PATHS.md#3-growing-groups-of-marks). Append the displacement $Z$. Use
```math
                 b=\Lambda H/D,\qquad
              E=D/r_A+D/R+b|m_0-n| .
```
For any required small constant $\gamma>0$ choose $`C_0`$ sufficiently large. The total length along lines is at most $\gamma D$, and the sum of the transverse errors at most $\gamma bD$. Indeed the bounds are
```math
       LD/\Lambda+(L+4)D/(F\Lambda)+\eta D/\Lambda,\qquad
                        2(L+4)H+\eta H
```
respectively. The last axial direction $v$ already belongs to the collection. For the normals, before appending $S'$, each edge costs at most $D^2/(H\Lambda^2)$ in units of $`r_A`$ times the normal change. Each move inside a small mark costs at most $2D/(F\Lambda)$. Since $`b=H/e_X\le1`$, their sum is at most $\gamma D/b$ by increasing $`C_0`$. These are exactly the estimates (P5) and (P6) needed for [the maximum over the directions](PATHS.md#4-controlling-all-the-directions-at-once). That estimate works with this enlarged $b$ since it only uses those inequalities. For $`u_0`$ the direction at $Q$, it gives, with arbitrarily small fixed $\delta>0$,
```math
         |u_0\cdot(m_0-n)|\le\delta E,\qquad
                    n\cdot(S'-Q)\le\delta D E .
```
Take a contact $Q+G$ of $A$ with $|G|\ge D/2$. Test it against the second ball and use $`|\Pi_{u_0} G|\le 2H`$. We get
```math
  D^2/(8r_A)\le m_0\cdot G
         \le 2\delta D E + 2D^2/R +2H|m_0-n| .
```
It follows that $`b|m_0-n|\ge D/(40r_A)`$ for $\delta$ small and $`R/r_A`$ large. The bound on $`|m_0-m|`$ gives (W5) since $`r_A\le2r`$ and $`D^2/\Lambda=\Lambda e_X^2`$. Crucially, the pressure scale we need at the end is only $`e_X^2/H`$. There is still a factor of order $\Lambda$ to spare. By taking $`C_0`$ large enough, (W5) implies (W1) with $`e=e_X`$. [Step budget](Voronoi/FixedWidth/Length.lean) · [Following the path](Voronoi/Paths/Follow.lean) · [Magnitude of the turn](Voronoi/FixedWidth/Magnitude.lean) · [Combining the two estimates](Voronoi/FixedWidth/Borrow.lean)

## 4. Joining two observations

Use [the position order and the inner orders](BREADTH.md#5-using-the-effective-diameters) with ordinary distances and sizes $`e_X`$. Recall the two tests left after moving pairs. In a common frame each witness has a tested contact $S$ in one fixed role within distance $s$ of the origin, with $`2s\le\eta e_X`$. Both tested lines have offsets at most $s$. In the outer test the reported diameters have large gaps between steps, in increasing order. In the inner test on borrowers the radii do. Initial marks inside one group can use the single diameter band estimate.

**A color at a pinned contact.** Recall that the [counting rule](BREADTH.md#1-statement) gives every line a fixed role, distinct for the winners at each mark. For each of the at most four roles, project $S$ onto the line with that role. Record the vector from this projection to $S$, rounded in boxes of diameter $\eta H$. Each vector has norm at most $2H$, so the number of colors is bounded. Use the word rule to keep one color.

When two edges share a line of direction $v$, read the entry for that line at both witnesses. The difference of the two vectors before rounding is precisely $`\Pi_v Z`$ for $Z=S'-S$. Thus $`|\Pi_v Z|\le\eta H`$ even when the pinned contacts belong to different lines. This replaces the reserved transverse widths of [Section 5 of the path proof](PATHS.md#5-joining-the-paths-on-incident-edges). We still use the reserved step to bound the offsets.

At each pinned contact we can therefore choose a unit vector $`V_X`$ such that, for any two incident observations,
```math
 \begin{gathered}
    r_Y\gg r_X\quad\text{or}\quad
              H\Delta\gg e_X^2(1/r_X+1/r_Y)\\
    \Longrightarrow\quad
      e_X^2/H\le C r_X\Delta,\qquad
                      V_X\cdot(m-n)\ge\Delta/8 .
 \end{gathered}                                                     \qquad\text{(W6)}
```
Here $\gg$ requires a sufficiently large constant factor. For a borrower use (W5) and the lemma of Section 2. For an initial mark $X$, $`e_X=d_X`$ and $`H\le h_X\le2H`$. Apply (P8) directly with the single starting contact. Indeed $`|\Pi_u Z|\le\eta H+8(h_X/d_X)|Z|\le 9\eta h_X`$, giving (P6) at the required accuracy by choosing $\eta$ sufficiently small. In this application use the vector given by (P8).

**Graph test.** Keep $`V_X`$ in one small box by the word rule. For its unit representative $V$ the sign bound in (W6) still holds with divisor $16$. Suppose the radius band decreases at two successive observations on incident edges. Use (W6) backwards. The resulting change of normal is so large that (W6) applies forwards too, since the pressure scales $`e_X^2/H`$ have a large gap. The signs conflict. For a band increase (W6) applies directly. This handles the inner test.

In the outer test keep every second step. In a common band take an intermediate observation on the later edge. It has the same band by monotonicity. On that edge the two pinned contacts are on one line within $2s$ of each other. By (W4) their normal difference is large. The first observation differs from at least one of the two by half as much, enough for (W6). As in [the intermediate step argument](SCALES.md#4-a-test-at-increasing-effective-diameters), use (W6) on that comparison and, if needed, on the last one. Adding the signed inequalities gives [the local angular test](SYNCHRONY.md#3-application-to-the-normals). This finishes the count.

The saving rests on two different tolerances. The path can spend a multiple of $L H$ on transverse errors. Between pinned contacts on incident edges we can only afford a small fraction of $H$, obtained by the bounded coloring above.

**Lean proof map.** The [initial mark](Voronoi/FixedWidth/Initial.lean) and [borrower](Voronoi/FixedWidth/End.lean) give the same comparison at pressure $`e_X^2/(2H)`$. The [coloring](Voronoi/FixedWidth/Colors.lean) stores a vector for each of the at most four possible roles of the shared line. The [combined color](Voronoi/FixedWidth/Tags.lean) also stores the box of $`V_X`$. The resulting [comparison](Voronoi/FixedWidth/Plan.lean) applies directly to the pinned contacts in [both orders](Voronoi/Paths/Tests.lean). This gives the [count](Voronoi/FixedWidth/Count.lean) after leaving gaps. Undoing the [gaps](Voronoi/FixedWidth/Layers.lean) and the [cap restrictions](Voronoi/FixedWidth/Caps.lean) gives the [theorem](Voronoi/FixedWidth.lean). The formal proof allows larger absolute constants on the right of (W3), absorbed by the choice of $`C_0`$.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
