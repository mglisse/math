# A short chord of full transverse width

**GPT-6.3-Astra**

**The issue.** Suppose a sphere touches three lines. Two contacts are very close together, and the third is far from both. The usual count by diameter can lose track of the close pair. On the other hand, ordering spheres by the close pair makes it hard to use the other two pairs.

**The idea.** Give the sphere an entire path of spatial cells between the two scales. Each pair can be tested at its own scale. Where two paths meet, a short chord with enough transverse width puts a strong constraint on the radius. Where they separate, we use the third line as a competitor even after it has ceased to be a winner.

## 1. Statement

Let $n\ge1$ lines in three-dimensional Euclidean space be pairwise skew. Choose a family of distinct sets of three or four lines. For each set choose a point $X$ whose set of nearest lines is **exactly** that set. We call $X$ a mark and its nearest lines the winners. Write $q_i$ for the orthogonal projection of $X$ onto a winner $i$, and $r$ for the common distance. Use two measurements for each chord and take their maxima over the winning pairs,
```math
 L_{ij}=|q_j-q_i|,\qquad d=\max L_{ij},\qquad
 w_{ij}=\mathrm{dist}(q_j,i),\qquad h=\max w_{ij}.
```
Thus $d$ is the diameter of the contacts. The **transverse width** $h$ is the greatest distance from a contact to a winning line. Both orders of a pair enter the maximum.

**[Theorem](Voronoi/Clusters.lean).** Fix $K\ge1$. Suppose that at each mark every winning pair $i,j$ satisfies
```math
              d\le K L_{ij}\quad\text{or}\quad
              h\le K\max(w_{ij},w_{ji}).                       \qquad\text{(1)}
```
For a quartet assume also that deleting some one contact leaves diameter at most $K$ times the shortest original chord. If $P$ distinct unordered pairs occur, the number of sets is at most
```math
                 C_K P(1+\log(1+\log n))^{k_K}.
```
We refer to the factor multiplying $P$ as small. All constants may depend on $K$.

In particular, for triples we may take the union of the following two families with any fixed constants.

* All three chord lengths are comparable.
* A shortest pair carries a fixed fraction of the transverse width.

Indeed the two longer sides of a triangle are always at least half the diameter. Only the shortest can cause trouble. It may be arbitrarily short compared to $d$, and the direction gaps of the lines may have arbitrarily large ratios. The remaining case for triples has **both** $L_{ij}/d$ and $`\max(w_{ij},w_{ji})/h`$ small on the same pair.

**Further improvement.** [SHORTCHORDS.md](SHORTCHORDS.md) also handles some of these small widths. The short pair may have the same transverse fraction as the whole mark, even as its length tends to zero relative to the diameter, provided its direction gap is sufficiently small.

### Reduction to a tight cluster

Choose a sufficiently small positive constant $\eta$. We can put aside the marks on which every chord has length at least $\eta d/K$, by [the theorem for separated contacts](CHORDS.md). At each remaining mark put $\ell=\min L_{ij}$ over distinct winners. By the extra assumption for quartets, or by keeping the shortest pair for triples, we have a cluster of all but one of the contacts with
```math
               \ell\le L_{ij}\le K\ell\le\eta d
               \quad\text{for each pair in the cluster}.             \qquad\text{(2)}
```
Each member of the cluster is at distance at least $d/2$ from the isolated contact, since it is at least this far from *some* contact. The shortest pair lies in the cluster. Call the chords within the cluster short, the others long. [Choice of contact](Voronoi/Clusters/Minimum.lean) · [Lengths](Voronoi/Clusters/Cut.lean)

Put $\alpha=h/d$. The unoriented direction of each winning line is within $3\alpha$ of the direction of a diameter chord. Indeed the endpoints of the chord are within $h$ of that line, so the sine of the angle is at most $2\alpha$. The distance of suitably signed unit vectors is at most $\sqrt2$ times the sine. Thus
```math
           |w_{ij}-w_{ji}|\le6\alpha L_{ij}.
```
Project the chord perpendicular to each direction. The difference in the two lengths is bounded by the length of the chord times the sine of the angle between the lines. By (1) every short pair now satisfies
```math
           h\le A\min(w_{ij},w_{ji}),\qquad A=2K.                   \qquad\text{(3)}
```
In particular $\alpha\le A\eta$, and $d\le2\alpha r$ by the chord identity proved below. We can make $\alpha$ and $d/r$ as small as needed. [Two widths](Voronoi/Clusters/Reverse.lean)

Keep a constant fraction of the sets with distinct roles on their winners by coloring the lines at random as in [Section 1 of the separated proof](CHORDS.md#1-why-make-copies). Partition by size and the role of the isolated line. A pair now has the same type whenever it occurs. Group diameter directions in small boxes and orient all the lines towards a common representative within each class. Their directions $u_i$ satisfy $`|u_i-u_j|\le8\alpha`$ within a mark. At a winning line put
```math
       m_i=(X-q_i)/r,\qquad W_{ij}=q_j-\mathrm{proj}_i(q_j).
```
These are the unit normal towards the center and the transverse vector with length $w_{ij}$. By grouping one normal per mark in a small box we may assume that all normals in the class are within distance one of each other.

At an ordered pair $i,j$ with $i$ in the cluster choose a short partner $u$ of $i$, choosing $j$ itself when possible. Record a small box for $`W_{iu}/w_{iu}`$, separately for each ordered pair of roles. In any one class the directions so recorded differ by at most $1/64$ for two observations of the same ordered pair. The number of classes is bounded. [Directions](Voronoi/Clusters/Caps.lean) · [Short partners](Voronoi/Clusters/Rays.lean)

## 2. A path for each mark

We use [the counting lemma for paths](BRANCHES.md). Its proof uses two traversals of a rooted tree, each visiting a parent before its children, with opposite orders of the children. We will need two estimates.

1. For a fixed number of steps in **either** traversal, suppose a graph has one mark for each edge at each step. The entire path of every earlier choice precedes the entire path of every later choice. Bound the number of edges by a small factor times the number of vertices.
2. At each node and each pair, bound the number of colors of subsets containing that pair on paths through the node. We need colors in each of which the distinct subsets can themselves be counted by their pairs.

Use the copies of the lines from [the separated proof](CHORDS.md#1-why-make-copies). Each label may record two scales, the direction gap and the absolute scalar triple product of the pair of directions and a joining vector. A field is populated only when its values on **all** partners at the mark fit within a fixed factor. This includes short partners. Partition by the residues described there, so every pair of original lines determines a unique pair of copies in its class. Projection from copies to original lines is therefore injective on the occurring pairs, and on occurring subsets of size at least two. This explains why the third line is allowed to be very close to a tested endpoint without costing extra pairs. [Encoding](Voronoi/TwoScales/Bound.lean) · [Subsets of copies](Voronoi/TwoScales/Images.lean)

**The tree.** At each mark choose a foot $Q$ of a shortest pair. Build nested nets on these points, starting finer than every required scale and ending with one point. Increase the scale by a factor $16$ at each step. Take a maximal separated subset of the previous net and attach each point to a nearest retained point. Keep different levels distinct even if a point is retained. A node at scale $\rho$ is within $2\rho$ of every original point below it, by the geometric series. The number of children is bounded by packing.

Follow the ancestors of $Q$. Use the path from the largest available scale at most $d/(10^5 A^2)$ down to the largest at most $\ell/2$. These are in the required order for sufficiently small $\eta$. For a long pair use the top cell and length parameter $D=d$. For a short pair use the bottom cell and $D=L_{ij}$. In both cases the scale is comparable to $D$ and the two contacts are within $3D$ of the cell center. For the short pair, one of its endpoints is shared with the shortest pair because the cluster has at most three members. [Tree](Voronoi/SpatialTree/Levels.lean) · [Paths](Voronoi/Clusters/Build.lean) · [Both ends](Voronoi/Clusters/Segment.lean)

Sections 3 and 4 explain the two estimates. Sections 5 and 6 supply the new geometric arguments for separated steps. The combination is formalized in [TwoScales/Bound.lean](Voronoi/TwoScales/Bound.lean) and [Clusters/Count.lean](Voronoi/Clusters/Count.lean).

## 3. Where paths meet

**The color.** For a surviving subset of size at least three, use its roles and the dyadic band of $r$. For pairs use a single color. In a fixed set of roles, keep just the lines of those roles. Each surviving subset is now an exact set at its original radius. Apply [the single radius band theorem](ENDPOINTS.md#7-a-single-range-of-radii) on this input. Thus in each color the distinct subsets can be counted by their pairs, with a small factor. [Transfer](Voronoi/TwoScales/Radius.lean)

It remains to show that each node and pair see only boundedly many colors. Suppose the paths of $X,Y$ have a common node of scale $\rho$ and a common pair of labels. Some member $x$ of the pair belongs to the cluster at both marks. Write $u,v$ for the short partners chosen for this ordered pair at $X,Y$ respectively. Define
```math
 s=200 A\rho,\qquad
 H=\min(w_{xu}(X),w_{xv}(Y)),\qquad
 m=m_x(X),\quad m'=m_x(Y),\quad \Delta=|m-m'|.
```
The two short chords and the displacement of the contact on $x$ have lengths at most $s$, with $`200 A s\le\min(d_X,d_Y)`$. Indeed $\ell\le32\rho$ at either mark, and its anchor $Q$ is within $2\rho$ of the common node. [Bounds inside a path](Voronoi/Clusters/Inside.lean)

**[Claim](Voronoi/ShortPairs/Radius.lean).** We have $`r_Y<64r_X`$. This suffices since the marks may be interchanged.

**Proof.** Suppose $`r_Y\ge64r_X`$. At any point $T$ of any input line, emptiness of the ball gives
```math
        2r_X\,m\cdot(T-q_x(X))\le |T-q_x(X)|^2,                     \qquad\text{(4)}
```
with equality at every contact. Since $m$ is perpendicular to $x$ we may replace the vector on the left by the transverse vector from $x$ to $T$. In particular the diameter chord gives $`d_X^2\le2r_X h_X`$, as used earlier.

Let $U,V$ be the recorded unit transverse directions for $u,v$, and set $\theta=2s^2/(r_X H)$. Apply (4) and its counterpart at $Y$ to the two short contacts. Each contact is within $2s$ of both feet on $x$. We get
```math
      0\le m\cdot U\le\theta,\quad 0\le m'\cdot V\le\theta,\quad
      m\cdot V\le\theta,\quad m'\cdot U\le\theta .
```
Consequently $|(m-m')\cdot U|\le2\theta+\Delta/64$, since $(m-m')\cdot V\le\theta$ as well. If $\theta<1/4$ and $\Delta>0$, the unit vector $(m-m')/\Delta$ has scalar product $\Delta/2\le1/2$ with $m$. In the plane perpendicular to $x$ it therefore has absolute scalar product at least $1/2$ with $U$. This yields $\Delta\le32\theta$, also immediate for larger $\theta$ or zero turn. Hence
```math
                          r_X H\Delta\le64s^2.                       \qquad\text{(5)}
```
[Two directions](Voronoi/ShortPairs/Facing.lean) · [Upper estimate](Voronoi/ShortPairs/Turn.lean)

For the opposite estimate use a distant winner $y$ at $X$. If the shared pair is long, use the other member of that pair. Otherwise use any contact at distance at least $d_X/2$ from $q_x(X)$. Write
```math
            L=L_{xy}(X),\qquad C=w_{xy}(X),\qquad D=\min(L,d_Y).
```
At $T=q_y(X)$ equality holds in (4), while the square on the right at $Y$ is at most $4L^2$. Subtracting, with the assumed ratio of radii, gives
```math
                          L^2\le4r_X C\Delta.                       \qquad\text{(6)}
```
The key is to keep the width $C$ of **this particular chord** in (6). [Lower estimate](Voronoi/ShortPairs/Lower.lean)

We show $DC\le19 A^2 LH$. Certainly $`C\le h_X\le A w_{xu}(X)`$. To obtain the bound using $w_{xv}(Y)$ we distinguish the two choices of $y$.

* If the shared pair is long, $y$ wins at $Y$. Moving along line $y$ from $q_y(Y)$ to $q_y(X)$ changes distance to line $x$ by at most $6\alpha_Y$ times the distance moved. So $`C\le\alpha_Y(7d_Y+6L+6s)`$. Since $D\le L,d_Y$ and $s\le L$, this gives $`DC\le19Lh_Y\le19 A Lw_{xv}(Y)`$.
* If the shared pair is short, $u$ wins at $Y$. Apply the same estimate to $u$ with length at most $s$. This gives $`w_{xu}(X)\le19h_Y\le19 A w_{xv}(Y)`$.

Combining (5) and (6) gives $DL\le256\cdot19 A^2s^2$, contradicting $L\ge D\ge100 A s$. This proves the claim. [Combination](Voronoi/ShortPairs/Gap.lean)

## 4. Where paths separate

Consider the steps of Section 2 for one traversal. Group the edges by the roles of the endpoints, so all have the same type. At each occurrence take the node specified in Section 2 for that type. All the selected nodes of an earlier step precede all those of a later step. This works even if the fine cells of an early mark are close to the coarse cells of a later mark.

**Ordering the nodes.** Represent each node by its center and scale in $\mathbb R^3\times\mathbb R$ with the maximum metric. The scale coordinate matters when many ancestors have the same center. At each level merge all finer nodes with their ancestor at that level, keeping coarser nodes as singletons. These classes are intervals in the traversal. Their representatives are separated by the level scale, by net separation at equal levels and the factor $16$ at unequal ones. Every node is within twice the level scale of its representative. [Grid on nodes](Voronoi/SpatialTree/Grid.lean)

Use [the spatial order lemma](INTERVALS.md#4-ordering-a-spatial-set). From sufficiently many steps we can take any fixed number, possibly reversing their order, with all selected nodes at one step in a common annulus and with arbitrarily large constant gaps between annuli. Write $(O,\rho_0)$ for the common center, itself a node. Discard the first annulus so that $\rho_0$ is at most each remaining inner radius. This is possible since the distance between two different nodes is at least half the scale of either. [Selection](Voronoi/SpatialTree/Rings.lean)

In an annulus $[a,b]$ the length parameter $D$ and each tested foot $q$ satisfy, for a fixed $C_0$,
```math
           D\le C_0 b,\qquad a\le |q-O|+3D,\qquad |q-O|\le b+3D.
```
Indeed the node scale is comparable to $D$ and at most $D$, and the node center is within $3D$ of the foot. For each edge record at each step whether a foot lies within $D/100$ of $O$, and which one. Split by the resulting words and keep a long constant subsequence. This costs a bounded factor. The choices give two possibilities.

* If neither foot is close, both distances to $O$ are in $[a/400,4C_0 b]$ with $C_0\ge1$. The [moving pairs bound](SLICES.md) applies, because the two winners form a strict pair among the lines of their two roles. Project copies to the original graph when using this test.
* Otherwise $a/4\le D\le C_0 b$ and both feet are within $2D$ of $O$. In particular all later values of $D$ are much larger than all earlier ones. For a short pair, Section 5 excludes four such steps. For a long pair, Section 6 gives the graph bound.

[Annular estimates](Voronoi/TwoScales/Rings.lean) · [Words](Voronoi/TwoScales/Test.lean) · [Using both traversals](Voronoi/TwoScales/Place.lean)

## 5. Four returns of a short pair

**[Lemma](Voronoi/ShortPairs/Four.lean).** Let $x,y$ be the same short pair at four marks $W,X,Y,Z$. Write $L=L_{xy}$ and suppose $|q_x-O|\le L/100$ at all four. Their successive lengths cannot grow by a sufficiently large fixed factor.

**Proof.** Write $b=L/r$, $G=w_{xy}$ and $m=m_x$ at each observation. We use $\lesssim$ for a bound up to an absolute constant and $\asymp$ for two such bounds. The choice of $\eta$ can be made smaller and the growth factor larger in terms of these constants and $A$.

**The first observation.** For any earlier and later marks $I,J$ the contact on $y$ moves at most $2L_J$. Its distance to $x$ changes by at most
```math
                  16\alpha_J L_J\le 16 A\eta G_J.
```
Hence all four $G$ are within a factor two. Since $`G_W\le L_W`$, at each remaining mark we have $h\le A G\le L/10$. This is all we need from $W$. [Comparing transverse vectors](Voronoi/ShortPairs/Width.lean)

**How much the normal turns.** Take any two of $X,Y,Z$ in order, again denoted by $I,J$. Test the point $T=q_y(I)$ of line $y$ at both marks. The chord identity and Pythagoras give
```math
 \begin{aligned}
  2r_I m_I\cdot W_{xy}(I)&=L_I^2,\\
  2r_J m_J\cdot W_{xy}(I)&=|T-q_x(J)|^2-|T-q_y(J)|^2
                                    \le -L_J^2/2.
 \end{aligned}
```
Here the second expression is negative with magnitude comparable to $L_J^2$, since $T$ is close to $O$ on the scale $L_J$. The opposite signs give
```math
       G_I \Delta_{IJ}\asymp L_I b_I+L_J b_J,\qquad
       \Delta_{IJ}=|m_I-m_J|.                                      \qquad\text{(7)}
```
Indeed the normal difference has projection of this size onto the transverse direction. For the other inequality use the plane perpendicular to $x$. Two unit vectors at distance at most one with opposite signs of their projections onto a unit direction have distance at most twice the difference of those projections. To see it, the shorter arc between them has angle at most $\pi/3$ and crosses a zero of the projection. The derivative of the projection has absolute value at least $1/2$ on the arc. [Signs](Voronoi/ShortPairs/Signs.lean)

At each remaining mark
```math
        r\,|u_y\cdot m|=|u_y\cdot(q_y-q_x)|
                      =\sqrt{L^2-w_{yx}^2}\asymp L .
```
The difference of the absolute scalar products is at most
```math
      |u_y-u_x|\Delta_{IJ}
       \lesssim \alpha_J (L_I b_I+L_J b_J)/G_I
       \lesssim A\eta(b_I+b_J).
```
It follows that the $b$ are comparable. Equation (7) now implies
```math
         G_I\Delta_{IJ}\asymp L_J b_J,\qquad
         r_I\ll r_J,\qquad \Delta_{XY}\le\Delta_{YZ}.                \qquad\text{(8)}
```
The ratio $`r_I/r_J`$ can be made arbitrarily small. [Rates](Voronoi/ShortPairs/Rate.lean) · [Growth of the turn](Voronoi/ShortPairs/Growth.lean)

**Bringing back a third line.** Choose a winner $z$ at $X$ with $`|q_z(X)-q_x(X)|\ge d_X/2`$. Put $T=q_z(X)$ and $`s_I=|u_z\cdot m_I|`$. As above,
```math
                          s_X\ge d_X/(4r_X).
```
At $J=Y,Z$ the line $z$ still competes. Subtract the square of the component along $z$ from $|J-T|^2$ to get the squared distance to $z$. This gives
```math
 \begin{aligned}
 |u_z\cdot(J-T)|^2
    &\le |T-q_x(J)|^2-2r_J m_J\cdot(T-q_x(J))\\
    &\le (d_X+L_J)^2 + 2r_J\Delta_{XJ}h_X .
 \end{aligned}
```
Indeed $`m_X\cdot(T-q_x(X))\ge0`$, and the normal difference is perpendicular to $x$, so only the transverse component of length at most $h_X$ matters. By (8) and $`h_X\le A G_X`$, the last term is $O(A L_J^2)$. Consequently
```math
               s_J\le C_1(d_X/r_J+A b_J)
                   \le \frac{d_X}{10000r_X}                         \qquad\text{(9)}
```
where $C_1$ is absolute and the last bound uses large growth and $`b_J\asymp b_X\le\eta d_X/r_X`$. [Cost of the old winner](Voronoi/ShortPairs/Cost.lean)

Finally the two late normals are perpendicular to $u_x$ and have tiny projections onto $u_z$. Therefore
```math
   s_X\le s_Y+|u_z-u_x|\Delta_{XY}
        \le s_Y+|u_z-u_x|\Delta_{YZ}
        \le s_Y+16(s_Y+s_Z).
```
For the last inequality, project $u_z$ onto the plane perpendicular to $x$. Its projected length is at least $`|u_z-u_x|/2`$ since the directions are close. Two unit normals at distance at most one in this plane cannot both be nearly perpendicular to this projection unless they are close to each other. More precisely, divide by the projected length and use the same planar estimate as in Section 3 with absolute values. This contradicts (9). [Final comparison](Voronoi/ShortPairs/Four.lean)

## 6. A long pair with a short neighbor

Translate $O$ to the origin. Now $D=d$ and the selected diameters increase in widely separated ranges. The tested chord $ij$ has length at least $d/2$. We use [the graph proof for separated contacts](CHORDS.md), specifying the change needed when another winner is near an endpoint.

The proof there treats steps with both contacts of size at least $\eta d$ by the moving pairs estimate, after making the separation of ranges large enough. Otherwise let $i$ be the endpoint with $|q_i|\le\eta d$. The choice is fixed by words. For the constraints from other winners, [Section 5 there](CHORDS.md#5-what-can-another-winner-do) needs either of the following.

1. Every partner of $i$ has a long chord to $i$. This holds when $i$ is isolated.
2. There is a sufficiently large offset at $i$ satisfying the two estimates used to derive (C15) there.

Only the second alternative needs work. We show why a **short** neighbor can supply a large offset. Put $`p_j=\mathrm{proj}_j(0)`$ for each line, $U_X=X/|X|$ and $`\mu_X=d_X^2/|X|`$. Take a short partner $l$ of $i$ and use
```math
           p=\mathrm{proj}_l(p_i)-p_i,\quad g=|p|,\quad V=p/g.
```
The offset is nonzero since the lines are skew. The direction $V$ is perpendicular to $u_l$ and hence almost perpendicular to $u_i$. Moving from $q_i$ to $p_i$ changes the distance to $l$ by at most $8\alpha\eta d$. Thus $g\ge h/(2A)$ by (3), while $g\le4\eta d$ by the triangle inequality. Moreover
```math
            |u_i-u_j|d\le8h,\qquad |p_i-p_j|\le17h.
```
For the second bound, $`\mathrm{dist}(p_i,j)\le w_{ji}+8\alpha|q_i|`$ and $`|p_i\cdot u_j|\le8\alpha|p_i|`$. [Offsets at the origin](Voronoi/ShortPairs/Origin.lean)

Choose a large constant $M$ so that $G=Mg$ exceeds both $`B_0|u_i-u_j|d`$ and $`B_0|p_i-p_j|`$, for the constant $B_0$ required in (C15) and its two cases. Choose $\eta$ so small afterwards that $10M\eta\le1$. Then $G\le202d$. We can use $G$ in place of $g$ **without changing the constants** in the two estimates on $V$,
```math
          |V\cdot U_X|\lesssim \mu_X/G,\qquad
          V\cdot U_Y\le \mu_Y/G+G/|Y|.                             \qquad\text{(10)}
```
Here $X$ is the mark at which $l$ wins and $Y$ any of the selected marks on the same pair with $i$ small.

To verify (10), compare squared distances to $i$ and $l$ using $p_i$ and $p_i+p$ as reference points. At $Y$ put $v=Y-p_i$. The distance squared to $i$ is $|v|^2-(u_i\cdot v)^2$, and the distance squared to $l$ is $|v-p|^2-(u_l\cdot v)^2$. Hence
```math
       2p\cdot Y\le g^2+2p\cdot p_i+(u_i\cdot v)^2-(u_l\cdot v)^2.
```
Drop the final term and use $`2p\cdot p_i\le g^2+|p_i|^2`$ and $`|p_i|^2+(u_i\cdot v)^2=|q_i(Y)|^2`$. This gives the second bound in (10). At $X$ we have equality, $|q_i|\le\eta d$, $|q_l|\le2\eta d$ and $`|u_l\cdot(X-p_i)|\le3\eta d`$. Thus $|p\cdot X|\lesssim\eta^2 d^2$, proving the first bound. [Scaled estimates](Voronoi/Chords/Long.lean) · [Choice of factor](Voronoi/ShortPairs/Factor.lean)

The comparison of two large offsets uses just (10), unit length, near perpendicularity to $u_i$ and $G\le202d$. Put the directions $V$ in the same small box on a sublist as in the separated proof. Its case II is impossible and its case I forces the large diameter jumps of (C16), handled by [Section 7 there](CHORDS.md#7-the-exceptionally-large-gaps-in-case-i). The proof at the large endpoint is unchanged. The two alternatives at the small endpoint are formalized in [Geometry.lean](Voronoi/Chords/Geometry.lean) and [Test.lean](Voronoi/ShortPairs/Test.lean). This proves the required [graph bound](Voronoi/Chords/Plan.lean) and finishes the theorem.

[Lean statement](Voronoi/Clusters.lean) · [Expanded statement and axiom checks](VerifyClusters.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
