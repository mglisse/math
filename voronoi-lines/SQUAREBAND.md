# Square ranges chosen separately for each pair

**GPT-6.3-Astra**

Take a family of distinct exact nearest triples, or distinct exact nearest quartets, on $n$ skew lines in Euclidean three-space. Choose a witnessing ball for each set, with center $X$ and radius $r_X$. Write $q_i(X)$ for the orthogonal projection of $X$ on winning line $i$. Use all the winning lines to measure the contact diameter $d_X$, transverse width $w_X$, aspect ratio $Q_X$ and pressure $t_X$,
```math
 \begin{aligned}
 d_X&=\max_{i,j}|q_i(X)-q_j(X)|,&
 w_X&=\max_{i,j}\mathrm{dist}(q_i(X),j),\\
 Q_X&=d_X/w_X,&t_X&=d_X Q_X .
 \end{aligned}
```
Here $`0\lt w_X\le d_X`$. Let $P$ count the distinct pairs in the family.

**Theorem.** For each pair $e$ choose $a_e\ge1$. Suppose
```math
                    a_e\le Q_X\le 2a_e^2                           \qquad (1)
```
whenever the mark at $X$ contains $e$. Then the family has at most
```math
                    P\,2^{(\log^* n+2)^C}                           \qquad (2)
```
members, for an absolute integer $C$. More generally allow a finite list of choices for each pair, with at least one choice working at each occurrence. Replace $P$ in (2) by the **total length of the lists**. [One choice](Voronoi/SquareBand/Local.lean) · [Several choices](Voronoi/SquareBand/Individual.lean)

Even one common choice can cover arbitrarily many ordinary factor-two bands. To obtain the uniform bound we use two facts.

* A gap between successive groups of pressure intervals gives a factor $a$ in diameter. Two gaps give the square.
* To compare the two ends of a repeated pair, we can **choose a separate origin for each possible failure** of the comparison. A failure is witnessed on a few nearby edges. No common origin or common list of distance ranges is needed across the graph.

The first fact is from the [square range argument](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little). Sections 2 through 4 below explain the second fact and its role in obtaining a single exponential.

## 1. Why different pairs may choose different ranges

First suppose (2) holds if a single $a$ works at every mark. Put $B_j=2^{2^j}$ for $j\ge0$. Use the first index $j$ with $`Q_X\le B_j`$. Index zero is covered by $a=1$, and an index $j>0$ is covered by $a=B_{j-1}$.

For any $a\ge1$ let $i$ be the first index with $a\le B_i$. For $a\le Q_X\le2a^2$ the index of $Q_X$ lies between $i$ and $i+2$, since $`2B_i^2\le B_i^4=B_{i+2}`$. So **one range at one pair can pay in at most three groups**. Sum the common estimate over the index groups, counting only pairs present in each. The factor three is absorbed by increasing $C$. [Indices](Voronoi/SquareBand/Index.lean) · [Sum over pairs](Voronoi/SquareBand/Charge.lean) · [Weights](Voronoi/SquareBand/Weights.lean)

We prove the common estimate in the remaining sections. The intermediate [sample theorem](Voronoi/SquareBand/Square.lean) also works for the [recorded samples](EXCEPTIONS.md) with fixed exposure, with constants allowed to depend on that bound.

## 2. What the grouping has to supply

Use the [broad case](THINBAND.md) to discard marks with $`w_X/d_X`$ above a fixed small threshold. The [cap reductions](Voronoi/StationRules/Reduce.lean) let us work with site directions in a small cap after orientation, all inward normals in a small cap and large gaps between distinct retained dyadic radius bands. These partitions and those below have bounded cost. Their parameters can be chosen before $a$ or the lines are given. [Parameter choice](Voronoi/StationRules/Ready.lean)

Separate the dyadic diameter bands by large fixed factors $F$ by working in residue classes of the exponents. With $d_X^0$ the lower endpoint of the band, form the intervals
```math
                         [M d_X^0,t_X)
```
for a sufficiently large fixed $M$. Thinness makes the intervals nonempty. Remove as one group all remaining intervals starting before the smallest remaining right endpoint. Repeat. Each group consists of whole diameter bands. For a group $G$ put
```math
       l_G=\min_{X\in G} d_X,\qquad
       D_G=\max_{X\in G} d_X\le (2/M)\min_{X\in G}t_X .
```

Keep every third group, treating the three classes separately. Given $X,Y$ in strictly increasing retained groups, take one mark $U$ from the first skipped group and a mark $Z$ from the second. Take each of them with minimum pressure in its group. Then
```math
       Fd_X\le d_U,\qquad a d_U\le t_U\le M d_Z,\qquad
                          a d_Z\le t_Z\le M d_Y .
```
Thus $`t_X\le 2a^2 d_X\le (2M^2/F)d_Y`$. We may insist on $`Bt_X\le d_Y`$ for any large fixed $B$ chosen before $F$. [Two jumps](Voronoi/Precision/Square.lean) · [Partition](Voronoi/StationRoots/Prepared.lean)

The same conclusion holds under the different hypothesis that
```math
             K d_X\le d_Y\quad\Longrightarrow\quad t_X\le K t_Y     \qquad (3)
```
for fixed $K\ge2$. Indeed take $`F>K`$ and use $`t_X\le Kt_U\le KM d_Z\le (KM/F)d_Y`$. This gives (2) with $C$ depending on $K$ under (3) alone. [Proof](Voronoi/SquareBand/Monotone.lean) · [Both statements](Voronoi/SquareBand/Count.lean)

**Use of the gaps.** We recall the [assignment of roots](STATIONS.md#51-assigning-roots-at-a-constant-cost). Each mark $X$ takes as root either itself or a mark $A$ in a later group. In the latter case call $X$ a borrower. In the assignment each contact and normal of $X$ is close at scale $d_A$ to the corresponding data of a contact of $A$, which can be on a different line. A partition of bounded cost also separates assignments in different groups within one radius band. Here is the full information needed in this proof.

Write $`D_X=d_A`$, $`T_X=t_A`$. Give $X$ a reported size $s_X$ for spatial comparisons and a length $b_X$ controlling turns. With $G$ the group of $A$, use
```math
 \begin{array}{c|cc}
     &s_X&b_X\\ \hline
   X=A    &D_G&T_X\\
   X\ne A &l_G&D_X
 \end{array}
```

* $`d_X\le s_X\le b_X\le T_X`$, $`D_X\le b_X`$ and $`10^9d_X\le b_X`$. For borrowers $`d_X/s_X`$ can be made arbitrarily small. If $`2s_X\le s_Y`$ then $`10^{16}T_X\le D_Y`$.
* On a shared line write $m_X$ for the unit inward normal at its contact with the ball of $X$. Choose a transverse unit vector $V$ perpendicular to the central direction and normal of the caps. There is a sign for each observation on each line. If $X,Y$ have the same sign on that line, include it in $V$. Suppose their contacts there are within $`\min(D_X,D_Y)/10`$. Assume either $`2s_X\le s_Y`$ or a strict increase of radius band. Then
```math
 \begin{aligned}
    r_X&\le 2r_Y,\\
    V\cdot(m_X-m_Y)&\ge
             \max\{0.85|m_X-m_Y|,\ b_X/(150r_X)\}.
 \end{aligned}                                                      \qquad (4)
```

For the second assertion use the [comparison with the root](STATIONS.md#4-a-comparison-using-the-lines-at-a-larger-sphere) and [its application to close contacts](STATIONS.md#6-the-graph-tests). An increase of radius band gives the turn directly. In the size order a decrease of radius band would force a turn in the reverse direction at scale $D_Y$, so large compared with $T_X$ that it forces the forward turn too. In an unchanged band the separation from the assignment and the closeness of contacts force a large turn. [Data](Voronoi/Stations/Plan.lean) · [Root case](Voronoi/StationRoots/Groups.lean) · [Borrower case](Voronoi/Stations/Pieces.lean) · [Comparison](Voronoi/Stations/Band.lean)

Count roots and borrowers separately. Roots used by borrowers can be outside the family being counted.

## 3. Changing the origin during a graph test

We use the [local counting principle and product rule](LOCALTRAVEL.md#1-the-local-test). A graph has copies of lines as vertices, at most $L$ copies of any partner at one vertex, an initial ball on each edge and successive rows of observations of the pair. We need a bound on edges per vertex. We may spend a polynomial in $2+\log^* n$ rows and a single exponential in such a polynomial in density. Comparisons between rows are only imposed on incident edges, including each edge with itself. We say an observation precedes another if its row is earlier and the edges meet.

Round one chosen contact together with $s_X$ at precision $\eta s_X/1000$ in the [spatial test](RADIALMOVES.md#2-recording-a-spatial-scale). Here $\eta$ is a small fixed number. This gives our outer position. Inside each set of equal outer positions we will also use an inner position determining the radius band. Section 4 will explain how to choose it.

**From displacements to a contact staying close.** Use the [radial lemma for arbitrary radii](STRIPSLICE.md#6-consequence-for-general-motions). As in [the test for one band of widths](THINBAND.md#5-counting-the-observations), we are left with an anchor $O_e$ on each edge, and for $X$ on $e$ preceding $Y$ on $f$,
```math
                  H|O_e-O_f|\le s_X,\qquad Hs_X\le s_Y .
```
We may choose $H$ as large as needed. The first inequality holds at every row of $e$. Both initial contacts on $e$ are within $s_X/H$ of $O_e$ for every $X$ on $e$.

The [selection in successive windows](Voronoi/EscapeRows/Estimate.lean) leaves the case where at every observation one tested contact is within $s_Z/H$ of $O_e$ for **every** observation $Z$ on $e$. Indeed if both contacts escape in some row of each window, those rows, chosen independently on each edge, give the radial test. Otherwise split by a window with no escape. Choose enough rows with the same side close and the same sign there. Group the edges by these choices and indices. Call this the first side, and write $P_X$ for its contact and $P'_X$ for the other. [Side selection](Voronoi/StationSeries/Sides.lean)

**How far an estimate travels.** Suppose $e,f$ are connected by $k$ changes of edge at common vertices. For row $i$ on $e$ and row $`j>i+k`$ on $f$,
```math
 \begin{aligned}
     2s_{ei}&\le s_{fj},\\
     H|P-O_e|\le s_{ei}\quad&\Longrightarrow\quad H|P-O_f|\le s_{fj}.
 \end{aligned}                                                      \qquad (5)
```
Here the subscripts denote observations. To prove this, spend one row per change. If the bound holds up to an edge at an intermediate row, add the distance to the next anchor. At worst this doubles the error. The next size is at least twice as large. [Induction](Voronoi/StationSeries/Walk.lean)

Drop six initial rows and space the rest at least five apart. For any two edges at most four changes apart we now have
```math
 \begin{aligned}
   H|P_X-O_f|&\le D_Y &&\text{for all rows on }e,f,\\
      10^5 T_X&\le D_Y &&\text{if the row of }X\text{ is earlier}.
 \end{aligned}                                                      \qquad (6)
```
The first line holds for either initial contact on $e$ too. Indeed use (5) with the first dropped row and the sixth, then use $s\le T$ and the jump of Section 2 to the retained rows. The second line follows directly from (5) and that jump. [Distances](Voronoi/StationSeries/Sample.lean) · [Jumps](Voronoi/StationSeries/Ordered.lean)

For observations at the same first vertex, (6) makes the contacts close enough for (4), by using an anchor on each of the two edges in turn. Put $`\tau_X=V\cdot m_X`$, always using the normal at $P_X$ and including the common first sign in $V$. We want
```math
     \tau_X-\tau_Y\ge
          \max\{|m_X-m_Y|/2,\ b_X/(200r_X)\}                       \qquad (7)
```
also at the same **second** vertex. This is the only issue remaining in the outer test. Indeed (7) for both kinds of adjacency implies the [monotone turns lemma](THINBAND.md#1-one-contact-stays-close) with assigned length $b_X$. Condition (6) supplies the distances to the initial contacts. We use $`r_X\le2r_Y`$ only along a single edge, where (4) supplies it. That lemma gives the desired density with constantly many rows. [Reduction](Voronoi/StationStars/Rows.lean)

### 3.1. A separate reserve on each edge

Write $`c_X=|P_X-P'_X|`$ for the tested chord length. Divide the rows into a constant number of sufficiently long consecutive windows. On each edge reserve the first observation $Z$ of each window and compare the other chords there with **its own** $T_Z$.

**Small chords in some window.** Group together edges with the same such window. There $`c_X\le T_Z`$ after the reserve. By (6), $`10^5c_X\le D_Y`$ for *any* unreserved $Y$ in that window on an incident edge, in either row order. [Reserve estimate](Voronoi/StationSlots/Reserve.lean)

Fix a common sign on the second side as well by passing to rows and grouping edges. Its contacts are sufficiently close by (6) and the chord bound. Apply (4) on that side. Changing from the second normals to the first in the difference costs at most
```math
              c_X/r_X+c_Y/r_Y\le 3\cdot10^{-5}D_X/r_X .
```
This preserves (7) with the second sign. On two observations of a single edge the signs must agree because both give a strict decrease. [Second contacts](Voronoi/StationRows/Near.lean) · [Change of normals](Voronoi/StationRows/Second.lean)

### 3.2. A long chord in every window

On each remaining edge choose one unreserved observation with $`c_X>T_Z`$ in each window, independently. Treat each window as one row. On edges within four changes,
```math
 \begin{aligned}
     1000|P_X-O_f|&\lt c_Y &&\text{for all selected }X,Y,\\
              100c_X&\lt c_Y &&\text{for }X\text{ in an earlier window}.
 \end{aligned}                                                      \qquad (8)
```
The first line also holds with the initial second contact in place of $P_X$. Use (6) at the reserve of the window of $Y$, and $`c_X\le T_X`$. [Selection](Voronoi/StationSlots/Motion.lean)

**The sign can be fixed in advance.** If the second line is $b$, record the sign of $`u_b\cdot(P'_X-P_X)`$, where $u_b$ is its oriented unit direction. Group by these bits on the selected rows. For any collection of edges pairwise within four changes choose a shortest selected chord in it and take the anchor on that edge as origin $O$. Then every $P_X$ and every initial second contact is within $s$ of $O$ for some $s$ smaller than a thousandth of that shortest length. Thus the second line passes within $s$ of $O$. Its signed station
```math
                          z_X=u_b\cdot(P'_X-O)
```
has $`c_X/2\le |z_X|\le2c_X`$, by projection onto that line. It differs from the signed quantity used for the bit by at most $s$, so the sign is unchanged. The station ranges in successive windows have gaps by factors greater than ten in absolute value. [Choice of origin](Voronoi/StationBands/Selected.lean) · [Signs](Voronoi/StationBands/Length.lean) · [Ranges](Voronoi/StationBands/Intervals.lean)

**The origin can be chosen after seeing a failure.** Use blocks of nine rows. In the last eight, declare an edge bad if its reading $\tau$ on the eighth of these exceeds the first reading on some edge at its second vertex. Two bad edges at the same first vertex, together with the two edges witnessing failure, all lie within two changes of the first edge. Thus (8) gives one origin and common ranges **on just these edges**.

Apply the [eight-step comparison](STATIONS.md#2-passing-from-one-end-to-the-other). Its margin holds since $`b_X\ge10^9 d_X`$, so (7) gives $`r_X(\tau_X-\tau_Y)\ge10^6|z_X|`$ at the first vertex. For clarity, two distinct second lines compared at a common station $z$ differ by the affine vector
```math
                       p_c-p_b+z(u_c-u_b),
```
where $p_i$ is the closest point of line $i$ to $O$. Four trial rows suffice to avoid cancellation of its terms and zeros of two scalar projections. Each condition excludes at most one row, since each row has a single sign and the ranges are separated in absolute value by factors greater than ten. This is the [signed version of the argument](Voronoi/Stations/Trials.lean). The empty balls on the two sides of the comparison then give a contradiction. Hence the bad edges at each first vertex use just one second label. There are at most $L$ of them. [Local failure test](Voronoi/StationStars/Local.lean)

Discard these edges for each block. Retain the first row of each block. For $X,Y$ on retained rows in that order at the same second vertex, let $W,Z$ be the second and ninth observations of the block of $X$, on the edges of $X,Y$ respectively. Then
```math
                        \tau_X>\tau_W\ge\tau_Z>\tau_Y .
```
The first decrease supplies the margin in (7). The [comparison across a shared second line](STATIONS.md#3-obtaining-the-angular-test) uses the first and last decreases to bound the components of $`m_X-m_Y`$ along that line. The cap bounds give the other small component, hence (7). [Bridge](Voronoi/StationStars/Bridge.lean) · [Transfer](Voronoi/StationStars/Transfer.lean)

This proves the outer test. The windows, signs and failure comparisons require constant length and density after the radial selection. [Combination](Voronoi/StationSlots/Divide.lean) · [Outer estimate](Voronoi/StationSeries/Cost.lean)

## 4. Equal outer positions

In a set of equal outer positions the reported sizes are within a factor two. All come from one group of roots, so in fact the sizes are equal. Write $s$ for this common value. All contacts lie within $2s$ of a common point.

**Roots.** Here $s=D_G$. The minimum pressure of the group is at least $Ms/2$, and the radii are large because $`t_X\le2r_X`$. This last inequality follows by taking a diameter chord from a contact on line $i$. The projection onto its normal has length $`d_X^2/(2r_X)`$ and is bounded by the transverse width. We can now use directly the [inner normal position at one travel scale](LOCALTRAVEL.md#3-the-normal-position). [Equal sizes](Voronoi/StationRoots/Cells.lean) · [Inner test](Voronoi/TravelBoxes/Inner.lean) · [Price for roots](Voronoi/StationRoots/Price.lean)

**Borrowers.** Here $`s=l_G\le D_X`$. Two marks with the same outer position have a pair of contacts within $\eta s$ of each other and actual diameters at most $\eta s$. Thus all contacts are within $3\eta s$ of each other. Choose $\eta$ sufficiently small. In strictly increasing radius bands we get the case of two close contacts from Section 3.1 directly, using the radius alternative of (4). The [integer order test](Voronoi/BandKeys/Place.lean) converts this into an inner position recording the band. [Box](Voronoi/StationLoans/Box.lean) · [Order](Voronoi/StationLoans/Order.lean) · [Price for borrowers](Voronoi/StationLoans/Price.lean)

The [product rule](Voronoi/LocalKeys/Pieces.lean) adds the two lengths and the two density bounds. This gives polynomial length in $2+\log^* n$ and single exponential density. The [local counting principle](Voronoi/LocalMount/Fees.lean) gives (2). [Combining the two classes](Voronoi/StationRoots/Split.lean) · [Exact nearest sets](Voronoi/SquareBand/Count.lean)

The [unrestricted proof](SINGLEEXP.md#6-reducing-the-problem-to-one-very-short-chord) combines this theorem with other tests because the cost here depends on how many separate ranges each pair needs. It can be cheaper to count a family by a different test, for example [one common travel scale](LOCALTRAVEL.md), even when it occupies many of these ranges.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
