# Ordering contacts by slicing the centers

**GPT-6.3-Astra**

Suppose an empty ball touches two lines. Draw the chord joining its contacts. Several such chords may cross the same plane. Can we order the chords so that the ones touching each line occur together?

Here is a situation where we can. The contacts on the two sides travel away from the plane, while the centers rise in a direction parallel to it. We cut the **space of centers** at a common height. A short argument with supporting planes then gives the order. The speeds along the lines can vary arbitrarily.

## 1. The geometric statement

Use orthonormal coordinates in three dimensions. Write $s$ for station, $y$ for the second coordinate and $z$ for height. For two families of lines $A,B$ consider a list of pairs $ij$ with $i$ in $A$ and $j$ in $B$. Each row of observations gives a center $X$ for every pair. The two nearest lines at $X$ are exactly $i$ and $j$ among the lines being tested. Write $P=q_i(X)$ and $Q=q_j(X)$ for the orthogonal projections of $X$ onto these lines.

Fix a station $a$ and a height $h$. Require at every observation
```math
              s(Q) < a < s(P),\qquad \max(z(P),z(Q)) < h < z(X).
```
From row to row, all three quantities
```math
                         z(X),\qquad s(P),\qquad -s(Q)
```
increase strictly. For each quantity the largest entry in the earlier row is smaller than the smallest entry in the later row.

**Slice lemma.** With sufficiently many rows, the pairs can be ordered so that each label occurs in a single block. The number of rows needed is bounded in terms of the number of tested lines alone, for a list of distinct pairs. [Formal statement](Voronoi/RisingRows/Blocks.lean)

Only six pairs at a time will be needed. Section 5 explains how to obtain these hypotheses when the motion of the contacts is specified only at shared lines.

## 2. Why a horizontal slice works

For a line $i$ use the score
```math
  F_i(X)=\tfrac12\bigl(|X|^2-\mathrm{dist}(X,i)^2\bigr)
        =\max_{P\in i}\bigl(X\cdot P-\tfrac12|P|^2\bigr).
```
Adding the common term makes this a maximum of affine functions of $X$. Its maximizing point is $q_i(X)$. Write $`F=\max_i F_i`$ with the maximum over both families. At a winning pair, every point $R$ of its contact chord supplies the inequality
```math
                        F(Y)\ge F(X)+(Y-X)\cdot R .                  \qquad (1)
```
Indeed it holds at both contacts, hence on their segment.

For now follow label $i$ on the $A$ side. At $X$ require $i$ to win, strictly among the $A$ lines. We may use its contact alone or a point on the chord with positive weight at that contact. In either case (1) is strict if another $A$ label wins strictly on its side at $Y$. The term supplied by $i$ at $Y$ is then strictly below $F(Y)$.

Suppose two such supports $R,R'$ come from distinct $A$ labels, at centers $X,Y$ respectively. Adding the strict inequalities gives $(Y-X)\cdot(R'-R)>0$. If the centers have the same height and the supported points the same station, only one product survives,
```math
                   (y(Y)-y(X))(y(R')-y(R))>0 .                       \qquad (2)
```
[Support on a chord](Voronoi/CenterSlice/Points.lean) · [Projection](Voronoi/CenterSlice/Projection.lean)

**Use of (2).** Suppose every pair has a winning center at one common height $H\ge h$. Starting where its chord crosses $s=a$, follow the chord to $P$. Then continue on line $i$ out to a common station $b$ beyond all these contacts. Assume every point of the continuation has support at some center of height $H$ with $i$ winning strictly on its side. We allow this center to vary along the continuation.

Viewed in the $(s,y)$ plane this is a continuous piecewise linear graph over $[a,b]$. At a fixed station, graphs for different $A$ labels cannot meet, by (2). So their vertical order at $a$ is their order at $b$. At $b$ the point depends only on the line. At $a$ their order agrees with the order of the chosen centers by $y(X)$, again by (2). Thus sorting those centers puts all occurrences of each $A$ label together.

The same argument toward decreasing stations works for $B$, starting with **the same centers**. This proves the claimed block order once the continuations have been supplied. [Graphs](Voronoi/CenterSlice/Trace.lean) · [Order](Voronoi/CenterSlice/Order.lean) · [Both sides](Voronoi/CenterSlice/Side.lean)

## 3. Continuing a support

Start at a winning center of height $H$ and suppose we have a continuous path of winning centers for the same pair. The center height stays at least $H$ and both contact heights stay below $H$. Suppose the first contact ends at or beyond station $b$.

The contact runs continuously along its line and therefore passes every intervening station. This also shows that the line has nonzero station component. At each desired contact slide its center toward it until the center has height $H$. This is possible since the contact is below $H$. The slide preserves the orthogonal projection. It also preserves each required win, by the triangle inequality. Every competing distance can decrease by at most the length of the slide, and the distance to the chosen line decreases by exactly that length. This supplies all the supports required in Section 2. The second contact gives the other continuation in the same way.

The two contacts need not reach their terminal stations simultaneously. They can even go back and forth along the path. [Sliding the center](Voronoi/CenterSlice/Slide.lean) · [Filling the interval](Voronoi/CenterSlice/Rays.lean)

## 4. Choosing one height and two terminal stations

Here is the reason for keeping paths in two different windows. At height $H$ we want both contacts **inside** the terminal stations. On a later part of each path we want both contacts to reach those stations. The first requirement is easiest to guarantee by restricting the whole first path. The continuation must have more room.

For a pair impose the strict pair win and the bounds
```math
       a < s(P) < b,\qquad -a < -s(Q) < c,\qquad z(P),z(Q) < h .
```
These are polynomial sign conditions of bounded format. By the path argument of [Appendix B](APPENDICES.md#appendix-b-uniform-real-algebraic-tests), the allowed centers have a bounded number of codes. Two with the same code can be joined in the allowed set in nondecreasing order of center height. To see the monotonicity, put height first in the decomposition, followed by the center coordinates, imposing equality of the first variable with the actual height. The path in the first variable is a segment. Successive lifts can add intervals of constant height. The number of codes is uniform even as $b,c$ vary. [Monotone lifts](Voronoi/Log/Rising.lean) · [Window formula](Voronoi/HeightPaths/Parameters.lean) · [Codes](Voronoi/HeightPaths/Codes.lean)

Let $K$ bound the number of vectors of codes, one entry per tested pair. Take more than $K(K+1)$ rows.

1. Choose outer bounds beyond all observed contacts. Keep $K+2$ rows with the same vector of codes. Reserve their last row $k$.
2. Now take $b$ to be the minimum of $s(P)$ on row $k$ and $c$ the minimum of $-s(Q)$ there. All earlier rows lie in this tighter window. Among the $K+1$ remaining rows choose two, $`i<j`$, with identical new code vectors.
3. Put $H$ equal to the least center height on row $j$. For each pair join rows $i,j$ in the tight window and rows $j,k$ in the outer one. Height is nondecreasing on the concatenation. It reaches $H$ on the first path, with both contacts strictly inside their bounds. From there the remaining path stays at or above $H$ until both contacts have attained their terminal stations.

Now Sections 2 and 3 apply, proving the slice lemma. [Path concatenation](Voronoi/HeightPaths/Return.lean) · [Two choices of rows](Voronoi/RisingRows/Paths.lean)

**Ties.** For the [recorded samples](EXCEPTIONS.md#3-what-a-small-test-actually-sees) of the incidence proof, a fixed small test can lose a bounded number of rows. Indeed, the exceptional centers on each tested pair occur in at most one row each by the strict height order. On the other rows the exposure lemma gives simultaneous strict pair witnesses on one nearby family of lines. All our initial inequalities are strict and there are only finitely many of them, so they persist. Choose the windows **after** this perturbation. [Exceptional rows](Voronoi/RisingRows/Recorded.lean) · [Recorded version](Voronoi/RisingRows/Test.lean)

## 5. From local travel to a small test

Consider a bipartite graph whose vertices are copies of lines. Each edge has one observation per row, with its endpoints among the nearest lines. Use a recorded sample with fixed exposure parameter and at most four roles. The two labels on each edge have distinct roles. Write $d_X$ for the diameter of all recorded contacts at observation $X$. Orient each line with unit vector $u_i$ such that $U\cdot u_i\ge 3/4$ for a common unit vector $U$. Write $r_X$ for the radius and $`n_i(X)=(X-q_i(X))/r_X`$ for the normal pointing toward the center.

Assume the following bounds with $D>0$ and origin fixed. The first two bounds concern the whole sample, as do the direction and normal conditions.
```math
   |q_i(X)|\le 201D,\qquad r_X\ge10^5D,\qquad
                   |n_i(X)-n_j(Y)|\le1/8.
```
Assign signs $+1,-1$ to the two sides. For observations $X,Y$ in earlier and later rows of edges incident at a copy of line $i$, including the same edge, assume
```math
    16r_X\le r_Y,\qquad
    \sigma_i\, u_i\cdot(q_i(Y)-q_i(X))\ge 10^6d_X .                  \qquad (3)
```
Here $\sigma_i$ denotes the sign of that copy. The [travel lemma](TRAVEL.md#2-a-comparison-on-one-line) is one way to get the second inequality.

**Local count.** Suppose each physical partner occurs at most $L$ times at a vertex. Once the number of rows exceeds a constant depending only on the exposure parameter, the number of edges is at most
```math
                         32(L+1)^2\,|V| ,
```
where $V$ is the vertex set. [Theorem](Voronoi/OpposedRows/Ends.lean)

To see how all comparisons become available, take a connected test of at most six edges, with any two linked by at most four changes of edge at a common vertex. Write $s$ for station along $U$, reversing $U$ if necessary to put the first side on the right.

**Passing to either contact.** Suppose we change from edge $e$ to edge $f$ at their shared line. Take row $i$ on $e$ and a later row $j$ on $f$, leaving one row before $i$ and one between $i,j$. Then the first contact of $f$ at $j$ is to the right of **both** contacts of $e$ at $i$, and the second is to the left of both.

For example, let the shared line move right. Write $x$ for its station and $y$ for the other station on $f$. On $f$ take rows $`k<i<t<j`$. From $k$ to $i$ to $t$, each advance of $x$ is at least $5\cdot10^5$ times the earlier diameter by (3). The rightward claim follows at once. Since $`|x_k-y_k|\le d_k`$ and $y$ moves left on $f$, we have $`y_t < x_i`$. Thus $`d_t\ge x_t-y_t\ge5\cdot10^5d_i`$. The move of $y$ from $t$ to $j$ takes it well to the left of $`x_i-d_i`$. The proof with signs reversed is identical. [Transfer](Voronoi/StationWalks/Transfer.lean)

A walk of length four now needs a gap of only ten rows. Allow two per change of edge and two for comparing two observations on the same edge. Start after one unused row. Reserve the first sampled observation of one edge and let $a$ be the station of either contact there. All subsequent rows straddle $a$, with both strict station orders across the entire test. [Walk](Voronoi/StationWalks/Walk.lean) · [Sampling](Voronoi/StationWalks/Sparse.lean)

**Center height.** Project any one normal onto the plane perpendicular to $U$ and normalize to get the height direction $N$. The projection has length at least $3/4$ since the normal is perpendicular to a line making scalar product at least $3/4$ with $U$. The weaker lower bound $3/8$ suffices. By the normal condition, $N\cdot n_i(X)\ge1/4$ throughout. Thus all contacts have height below $202D$, while
```math
                     202D < r_X/8 < N\cdot X < 2r_X .
```
The first part of (3) propagates along the same walks. Hence center heights increase strictly across the entire test too. Take $h=202D$. [Frame](Voronoi/OpposedRows/Pole.lean) · [Heights](Voronoi/OpposedRows/Box.lean) · [Rows](Voronoi/OpposedRows/Records.lean)

## 6. Counting copies

Give the copies of a physical pair at each vertex distinct numbers in $1,\ldots,L$. Split by the two numbers and by the ordered pair of roles, using at most $16(L+1)^2$ classes. In each class, different edges at a vertex have different physical partners.

At a second-side vertex call a spoke continuing if its first-side end also has another edge. If three spokes continue, take these and one continuation for each. This gives exactly the kind of small test of Section 5. Choose one copy of each physical pair in the test. The station and height comparisons apply to all the selected copies. The slice lemma gives an order on the physical pairs in which each label occurs in one block.

Each of the three distinct first-side labels meets the central second-side block and also occurs outside it. Each must therefore occupy the first or the last entry of that block. This is impossible. Charge continuing spokes to their second-side ends and all others to their first-side ends. There are at most two charges per vertex, proving the local count. [Picking copies](Voronoi/OpposedRows/Comparison.lean) · [Returning to the graph](Voronoi/SmallStars/Projected.lean) · [Charges](Voronoi/SmallStars/TwoEnds.lean)

For equal signs the contact order on short walks instead gives the [parallel plane test](LOCALPLANES.md). Its cost still depends on the number of copies through an iterated logarithm. [Equal signs](Voronoi/StationWalks/Equal.lean) · [Combined estimate](Voronoi/OpposedRows/Count.lean)

## 7. When no horizontal plane separates the centers from all contacts

The same slice lemma works when the contacts themselves rise. Take constants $h$ and $\lambda\ge0$. At an observation let $p=s(P)-a$ and $q=a-s(Q)$ be the two positive outward distances. In Section 1 we can replace the fixed bound on heights by
```math
           z(P) < h+\lambda p < z(X),\qquad
           z(Q) < h+\lambda q < z(X).                               \qquad (4)
```
Keep the same three row orders. A late contact can now be higher than all early centers. We only need a comparison at the station where we use it.

**Proof.** Impose (4) throughout both windows in Section 4. These are still polynomial inequalities of bounded format. Obtain $b,c,H$ as there, so $`H>h`$. For $\lambda>0$ shorten the target stations on the two sides from $b,-c$ to
```math
       \min(b,a+(H-h)/\lambda),\qquad
       \max(-c,a-(H-h)/\lambda).
```
At the common height $H$, both contacts are still strictly inside the shortened bounds by (4). Both targets are reached since the old ones were. At **any** intervening station on the left we have $h+\lambda p\le H$. Thus the left contact there is below $H$ and its center can be lowered to $H$. This is all that Section 3 needed. Use the same argument on the right. When $\lambda=0$ keep the original bounds. [Truncation](Voronoi/HeightPaths/Roof.lean) · [Two windows](Voronoi/HeightPaths/Return.lean) · [Choosing the height](Voronoi/RisingRows/Blocks.lean)

**A local criterion.** In a graph of copies, take any two observations of incident edges, earlier $X$ and later $Y$. Let $O$ be **either** tested contact of $X$ and $P,Q$ the left and right contacts of $Y$. Suppose $z(O)\le z(X)$ and
```math
\begin{aligned}
 \max(0,z(P)-z(O)) &< s(P)-s(O) < z(Y)-z(X), \\
 \max(0,z(Q)-z(O)) &< s(O)-s(Q) < z(Y)-z(X).
\end{aligned}
```
Allow the same edge twice. These strict inequalities pass along a walk. To carry the first inequality through a middle observation use its left contact. Add the two advances, the two differences of contact heights and the two differences of center heights. Each sum gives the required difference between the ends. For the other inequality use the right contact at the middle observation.

Select rows five apart in a test on six edges. Use one contact $O$ at the first selected observation to set $a=s(O)$ and $h=z(O)$. The rest satisfy (4) with $\lambda=1$ and the three orders. The argument of Section 6 therefore gives **constant density** with a constant number of rows. The number of rows depends only on the exposure parameter, and the density bound also allows for the number of copies of each partner at a vertex. [Transitivity](Voronoi/OutwardRows/Rays.lean) · [Walks](Voronoi/OutwardRows/Walk.lean) · [Test](Voronoi/OutwardRows/Small.lean) · [Graph bound](Voronoi/OutwardRows/Graph.lean)

For example, the criterion holds if the two displacements from $O$ are within one quarter of their respective reference lengths of vectors pointing horizontally in opposite station directions, the reference lengths are at most $r_Y/16$, the radii grow by factors of at least 16, and the inward normals at the tested contacts have height component at least $1/4$. [Estimates](Voronoi/OutwardRows/Estimate.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
