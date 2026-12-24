# Locating a contact to any fixed precision

**GPT-6.3-Astra**

**Question.** A triple of nearest lines gives three points of contact on an empty sphere. Knowing one pair of lines, how accurately can we locate at least one of the contacts? A given pair may be used many times. We want a short list of guesses, independent of which third line completes the triple.

**Answer.** Any fixed fraction of the contact diameter is possible. The total number of guesses is at most the number of pairs times an arbitrarily high fixed iterate of the logarithm, up to a constant. The guesses are points. They do not specify a diameter or an accuracy. The point that works may be near a different contact at different uses. These distinctions matter when comparing the result with [lists of balls](LEAPS.md).

## 1. Statement

Take $n\ge1$ pairwise skew lines in Euclidean three-space and any family of distinct sets of exactly three nearest lines. For each triple fix one witnessing center $X$, called a mark. Let $q_i(X)$ be its orthogonal projection on line $i$ and call the three projections on the nearest lines the **contacts**. Write $d_X$ for their diameter. Let $P$ count the different unordered pairs used by these triples.

**Point lists.** Fix $\varepsilon>0$ and an integer $r\ge1$. There are finite sets of points $Z_e$ for the pairs with
```math
                  \sum_e |Z_e|\le C_{\varepsilon,r} P L_r(n),
       \qquad L_0(n)=\max(2,n),\quad L_{j+1}(n)=1+\log_2 L_j(n).
```
For every mark and **each of its three pairs** $e$ there is some point of $Z_e$ within $\varepsilon d_X$ of at least one of the three contacts. One may require every point of $Z_e$ to be a contact of some mark **using** $e$. The same holds for [tested triples](QUARTETS.md#3-keeping-the-original-ties).

**Why use an interval?** If two marks have to be distinguished, the [moving pairs test](SLICES.md) wants both contacts of a repeated pair to move. A guess near just one of these contacts can prevent this. Put all three contacts into a single interval of one spatial order. Separated intervals will let us put **all** the contacts of a given step into the same annulus. This ensures movement at both ends of a repeated pair. Conversely we arrange the order so that every point of a mark's interval is close to some contact of that mark.

[Lean theorem for skew lines](Voronoi/Spots/Result.lean) · [Meaning of the lists](Voronoi/Spots/Sorted.lean) · [Colored version including the tests](Voronoi/Spots/Obtain.lean). The applications in Sections 5–7 are on paper.

## 2. Making the intervals

Take $0<\varepsilon<1/10$ by decreasing it if necessary. Let $S$ be the finite set of all contacts. We can partition the marks into a bounded number of parts, with the bound depending only on $\varepsilon$. In each part there is an order of $S$ and, for each mark $X$, an interval $I_X$ of that order such that
```math
 \{q_i(X):i\text{ nearest at }X\}
 \ \subseteq\ I_X\ \subseteq\
 S\cap\bigcup_i B(q_i(X),\varepsilon d_X).                         \qquad (1)
```
Here the union uses the three nearest lines. We use open balls.

**Grid.** Use nested half-open cubes of side $2^j$. Choose one contact $p_X$. Give the mark the least level $j$ with $2^j\ge100 d_X$. We can use a bounded choice of translated grids so that the ball of radius $2d_X$ about $p_X$ stays inside its cube $C_X$ at this level. In each coordinate take translations zero and $2^M/3$ where $M$ is an upper bound on the levels. At a given level the two sets of boundary coordinates are separated by a third of a side. Thus one translation works, and the three choices are independent.

Choose $k$ so large that $`200\sqrt3\,2^{-k}<\varepsilon`$. Split by the residue of $j$ modulo $k$. Keep just the grid levels in this residue. Each cube now has $2^{3k}$ children. Each child of $C_X$ has diameter less than $\varepsilon d_X$.

**Order.** In $C_X$ select the children containing one or more of the three contacts. Split the marks by the set of child indices selected, indexing children by their relative positions in the parent. There are only boundedly many possibilities. In a part put the selected child indices first at **every** node and visit the children in this order. The points of each cube are consecutive. Take for $I_X$ the points of $S$ in the selected children of $C_X$. This proves (1). Only finitely many levels are needed, using a common top cube or finitely many top cubes and continuing down to singletons.

Notice that the ordering is done once for an entire part. No factor depends on the number of diameter ranges. The [Lean construction](Voronoi/Spots/Families.lean) uses nested nets with a bounded number of children and gives the same order property.

## 3. Separated intervals give the graph test

Fix $r$. A factor is **small** if bounded by a fixed power of $L_r(n)$ times a constant. Use [the counting conventions of RANGES.md](RANGES.md#1-counting-conventions), including the version of the moving pairs estimate with a small factor for each fixed $r$. We can use as many steps as needed in terms of $r,\varepsilon$.

First assume the lines have three colors and every triple uses all three. For tested triples split by the omitted color and remove the lines of that color for this argument. For exact triples we explain how to remove the assumption at the end of Section 4.

Suppose a graph on some of the lines has a mark for each edge at each step. The mark must contain that edge. Require **every** $I_X$ of one step to precede every $I_Y$ of the next. We claim the number of edges is at most the number of labels times a small factor.

Take as one block the union of **all three contacts** of all the marks of a step. By (1) these blocks are in successive disjoint intervals. Apply [spatial selection](INTERVALS.md#4-ordering-a-spatial-set). With sufficiently many steps we get as many concentric annuli as needed, with any fixed separation between the ranges of distances, each containing an entire block. In particular **both ends** of every edge lie in the prescribed annulus at the selected step.

The spatial selection proof applies in our order. At the first scale where a cube contains $m$ entire blocks, each child contains fewer than $m$. At the child scale only a bounded number of cubes meet a fixed enlargement of the parent. Each meets at most $m+1$ blocks, counting partial ones. This supplies the far block for the induction. We may start with a single cube containing $S$ by placing all top cubes inside a sufficiently large cube with boundaries on the top grid and subdividing it into cubes down to the top level.

Split the graph by the colors of the endpoints. For exact triples the two lines of each edge are the exact nearest pair among the labels in this part of the graph. Use [the moving pairs estimate](SLICES.md), or for tested triples [the version with exceptions](QUARTETS.md#5-the-strict-comparisons). This proves the claim. [Selecting the annuli](Voronoi/Spots/Order.lean) · [Testing movement](Voronoi/Spots/Move.lean)

## 4. Paying for the points

Use the points in the order of Section 2 as times. For each pair independently take a family of disjoint intervals $I_X$ for its marks. Choose greedily by the earliest right end, removing every interval that contains that end, and continue until the list is empty. The chosen right ends hit every demand for the pair.

Request the pair at the chosen ends. If some graph recurs in many disjoint successive blocks of times, take one chosen end for each edge in each block. Keep alternate blocks. At a retained block after the first, the corresponding $I_X$ starts after the end used by that edge in the preceding discarded block. Thus we get precisely the separation in Section 3, across the entire graph.

Apply [the repetition bound](RECURSION.md) and [the price and rounding argument](INTERVALS.md#2-paying-for-simultaneous-access) to these requests. We get at most $P$ times a small factor directed intervals, with a small number of outgoing neighbors per label at a time. Each request is covered, allowing a record of the pair at the requested time in place of a direction. A single time may have many records. For this convention see [the treatment of coincident times](DOUBLE.md#2-lists-paths-and-three-geometric-tests). Positions skipped in forming the ordered list can use the lists of the next occupied time.

For each pair keep the points at the ends of its directed intervals and all its individual records. At a mark $X$, if one pair has no such point in $I_X$, a directed interval of that pair covers **all** of $I_X$. This follows because it contains one chosen end in $I_X$, while both its ends are outside. Among the missing pairs choose such a direction with earliest start and delete its head.

The opposite pair has a stored point in $I_X$ or its own start at or after the chosen start and before $I_X$. In either case it has a stored point where the chosen direction is available. The tail is one of its two labels. This reconstructs the triple from a stored point with its pair and a choice from a small list. We have therefore bounded the number of marks with any missing pair by $P$ times a small factor. Add a contact at each such mark to all three lists. For the other marks (1) gives the result.

Sum over the bounded partition. Applying the proof with $r+1$ absorbs any fixed power of $L_{r+1}(n)$ in $O(L_r(n))$. This gives the size bound for colored lists. [Counting the directions](Voronoi/Spots/Table.lean) · [Recovering missing pairs](Voronoi/Spots/Supply.lean) · [Adding up](Voronoi/Spots/Bill.lean)

**Removing the colors.** Fix the witnesses. Write $U_X$ for the union of the three closed balls of radius $\varepsilon d_X/2$ about the contacts of $X$. Visit marks in order of increasing diameter, breaking ties arbitrarily. Keep a mark $X$ if it has a pair $e_X$ such that
```math
  U_X\cap U_Y=\varnothing\quad
  \text{for every earlier kept }Y\text{ using }e_X .                  \qquad (2)
```
Choose one such pair for each kept mark. If the lines already have colors, as for the tested version, retain them. Otherwise color the lines independently and uniformly with three colors. Some coloring gives three different colors on a constant fraction of the kept marks.

Apply the colored estimate with precision $\varepsilon/2$ to this fraction. Each such $X$ uses a point of the list of $e_X$ in $U_X$. By (2) no two of them can use the same point of the same list. Hence there are only $`O_{\varepsilon,r}(P L_r(n))`$ kept marks in all.

For each kept mark put **all three** of its contacts on the list of **each** of its three pairs. If $X$ was skipped, then for every pair of $X$ some earlier kept $Y$ uses it and $U_X$ meets $U_Y$. Two contacts, one at each mark, are therefore within $`\varepsilon(d_Y+d_X)/2\le\varepsilon d_X`$. This proves the statement, including the origin of each stored point. [Greedy choice](Voronoi/Spots/Greedy.lean) · [Keeping the witnesses](Voronoi/Spots/Test.lean) · [Disjointness](Voronoi/Spots/Disjoint.lean)

## 5. The direction forced by a long pair

Now use the [reductions for thin triples](DOUBLE.md#2-lists-paths-and-three-geometric-tests). Write $h$ for the greatest distance from a contact to a marked line, $Q=d/h$ and $t=dQ$. The shortest contact chord has length at most $10^{-8}d$. We may take $Q\ge10^6$. Each of the two long pairs has chord of length at least $d/2$ and transverse width at least $h/18$.

Apply Section 1 with $\varepsilon=10^{-6}$. For a long pair, the stored point $Z'$ is within $2\varepsilon d$ of a contact of **that pair**. Indeed any missing contact belongs to the short chord. Record also which end is near, at the cost of a factor two. Name this end $a$, the other $b$, and put $Z=q_a(Z')$. Orthogonal projection does not increase distance, so
```math
                               |q_a(X)-Z|\le 2\varepsilon d.
```
The point $Z$ is fixed by the entry and choice of end.

**Turn.** If the same entry and end serve two marks $X,Y$ in radius bands separated by a factor $10^{16}$, their inward unit normals $`m_i=(i-q_a(i))/r_i`$ at that end satisfy
```math
             |m_X-m_Y|>10^{-10}(t_X/r_X+t_Y/r_Y).                 \qquad (3)
```
Otherwise the [midpoint calculation](DOUBLE.md#6-when-a-change-of-band-forces-both-contacts-to-move) applies with the normals at $a$. If $a$ is the far end, the same proof interchanges the ends of the long chord. The two diameters have ratio at least $10^{14}$ and **both** contacts move at least a twentieth of the larger diameter. This is impossible at $a$. The separation in (3) uses the full pressure length. It needs no common origin for different pairs.

### Two linear forms

There is a second way to see what the point supplies. Write $u,v$ for the two unit directions, aligned so that $\sigma=|u-v|\le8/Q$. Put
```math
              p=q_b(Z)-Z,\qquad A=m\cdot p,\qquad D=m\cdot v
```
where $m$ is the normal at $a$. At every use of this entry,
```math
 \left|\frac{-2A}{rD^2}-1\right|\le12\varepsilon+\frac{9}{Q^2},
 \qquad d\asymp r|D|,\qquad
 \frac{t}{r}\asymp\min\left(\frac{|A|}{|p|},\frac{|D|}{\sigma}\right).      \qquad (4)
```
Here $\sigma$ is positive, as the proof also shows. The constants are absolute.

**Proof.** Write $q_a(X)=Z+s u$ and $G=p-s(u-(u\cdot v)v)$. Then $G$ is the perpendicular from $q_a(X)$ to $b$. The chord $F$ from $q_a(X)$ to $q_b(X)$ is $G+rDv$. Hence $|G|\le h$ and $d/3\le r|D|\le d$. Equality of distances gives
```math
         2r\big(A+s(u\cdot v)D\big)=|G|^2-r^2D^2.
```
This proves the first inequality and in particular $A<0$.

Also $h\asymp\max(|p|,d\sigma)$. Indeed $|p-G|\le 2\varepsilon d\sigma$ and $d\sigma\le8h$. In reverse, the distance of $q_b(X)$ to $a$ is at most $|G|+d\sigma$ by projecting $F$ perpendicular to $u$. Use the width bound $h/18$ on the pair. Substituting these estimates in $t/r=d^2/(hr)$ proves (4).

The last minimum is, up to constants, the distance from $m$ on the normal circle to the nearer zero of the two linear forms. For $D$ the norm of the restricted form is comparable to $\sigma$ when positive. For $A$ it is comparable to $|p|$ since $p$ is perpendicular to $v$ and $u$ is close to $v$.

## 6. Three pressure laws

The two long pairs **both know the same quantity**, up to constant factors. There is a choice of three quantities, and the same choice works on both pairs at the mark. The short pair may have much smaller direction gap than either long pair, so we distinguish the three gaps by subscripts.

Keep the assumptions of Section 5, writing $x,y$ for the short ends and $z$ for the other end. Assume also $Q\sigma_{xy}\le10^{-8}$ and that the short width $G_{xy}$ is at most $10^{-8} h$. For a long pair $e$ let $\sigma=\sigma_e$, let $a_e$ be the distance between its lines, and write $c_e=|p|$ for the distance from its stored point projected onto its near line to the other line. Here “near” refers to the choice in Section 5, fixed by one bit. Partition into the following three classes.

```math
\begin{array}{c|c|c}
\text{Class} & \text{Quantity at the mark} & \text{Estimate from either long pair}\\
\hline
\mathrm{A} & t/r^2 & \sigma_e^2 a_e^2/c_e^3\\
\mathrm{B} & t^2/r & a_e/\sigma_e^2\\
\mathrm{C} & t & c_e/\sigma_e^2
\end{array}
```

Each estimate is within absolute constant factors in its class. Class B needs only the lines. In particular it works **even if there are no point lists**. In the other classes the estimate can depend on the entry. All estimates are for a single mark. No change of radius or separation condition is needed.

### A determinant estimate

Work with one long pair. Write $\lambda$ for the sine of the angle between its directions, so $\sigma/2\le\lambda\le\sigma$. In the plane perpendicular to $u$ use the unit vector $w$ in the direction of the projection of $v$, and a common normal $N$ to the lines. Write
```math
           m=\xi w+\eta N,\qquad D=\lambda\xi,\qquad
           |p\cdot N|=a_e.
```
The last equality holds because $p$ joins the two lines. Let $c'$ be the length of $p$ projected into this plane. Then $`c_e/2\le c'\le c_e`$, since $p$ is perpendicular to $v$. By resolving this projection along $m$ and the perpendicular $-\eta w+\xi N$ we obtain
```math
      \left|a_e-|\xi|\sqrt{(c')^2-A^2}\right|\le |A|,
      \qquad
      \big|a_e-|A|\big|\le c_e|\xi|.                                \qquad (5)
```
For the second inequality use $`|A|\le a_e+c_e|\xi|`$ and the first inequality. By (4) and $d/3\le r|D|\le d$,
```math
                 d\sigma|\xi|/14 \le |A| \le d\sigma|\xi|.
```
Thus a long perpendicular $p$ forces $`a_e\asymp c_e|\xi|`$. A very short one forces $a_e\asymp |A|$. The calculation also works at the actual near contact, taking $Z=q_a(X)$.

### Choosing the class once for both pairs

**A.** If one long pair has $d\sigma_e\le10^{-5}h$, both have $d\sigma_e\le2\cdot10^{-5}h$ since their gaps differ by at most $\sigma_{xy}$. On each, $c_e\asymp h$. Indeed the width is at least $h/18$ and at most $`c_e+2d\sigma_e`$. Hence (5) gives $`a_e\asymp c_e|\xi|`$. Since $d/r\asymp\sigma_e|\xi|$,
```math
               \frac{t}{r^2}=\frac{(d/r)^2}{h}
                     \asymp \frac{\sigma_e^2 a_e^2}{c_e^3}.
```

In the two remaining classes $d\sigma_e\asymp h$ on both pairs. Thus $t\asymp d/\sigma_e$.

**B.** On some long pair suppose one actual contact has distance at most $10^{-3}d\sigma_e$ to the other line. The corresponding contact on the other long pair has distance at most $10^{-2}d\sigma_{e'}$ to its other line. To check this at the short ends, their distances to $z$ differ by at most
```math
                 G_{xy}+\ell\,\sigma_{yz}.
```
Indeed travel first from the contact on $x$ to its projection on $y$, then along $y$ for a distance at most $\ell$. At $z$, the two distances differ by at most $`G_{xy}+2d\sigma_{xy}`$. Use the projection onto $x$ of the contact on $z$, then the point on $y$ reached by traveling the same signed length from the projection onto $y$ of the contact on $x$. Interchange $x,y$ for the converse. Here the two long gaps have ratio between $0.99$ and $1.01$.

Apply (5) at these actual contacts, ignoring the stored points. Then $a_e\asymp |A|\asymp d^2/r$, giving $`t^2/r\asymp a_e/\sigma_e^2`$ on both long pairs.

**C.** Otherwise each actual contact on each long pair has distance at least $10^{-3}d\sigma_e$ to the other line. Replacing the contact by $Z$ changes this distance by at most $2\varepsilon d\sigma_e$, by projection along the near line. Hence $`c_e\asymp d\sigma_e`$. This gives the third row.

### What the estimates say about counting

For example, at one long entry in a fixed radius band the pressure stays within constant factors separately in each class. In increasing, widely separated bands it grows quadratically with radius in A, as its square root in B, and stays within constant factors in C. In the next section the first case we can count is C. Grouping by a common $t$ there works once we find out which values the short pair can predict.

## 7. A first count with no cost for choosing origins

**Proposition.** Restrict to class C and
```math
                  H=\ell/\sigma_{xy}\le dQ^{0.95}.                 \qquad (6)
```
For every fixed integer $j\ge1$ we have $`O_j(P L_j(n))`$ marks, also for tested triples. Here class C is defined by the decisions in Section 6, using actual contacts. Thus it can be specified before making any lists.

**Plan.** Each long pair can estimate $t$ from a list entry. Give the short pair a guess $T$ for $t$ by using another mark of the same radius band. This guess can fail by an arbitrarily large factor. We will count the marks with a bad guess by radius band, and the others by pressure. The argument does not assign groups with common origins.

### A larger mark at the short pair

We recall precisely what we take from [DOUBLE.md](DOUBLE.md) through [Section 8](DOUBLE.md#8-when-the-short-pair-determines-a-direction), using [the accounting of RANGES.md](RANGES.md#3-accounting-for-the-remaining-factor). Here paying means bounding the number by $P$ times a small factor as in Section 3.

Take the initial reductions there. We may suppose no mark covers another. Indeed the [greedy reduction](DOUBLE.md#4-a-greedy-reduction-at-much-larger-diameters) only asks for the bound on such subfamilies. Then the short pairs **with their bands** are paid for. After paying for some marks directly, on each remaining short pair and band we have a mark $F$ of largest diameter $D=d_F$. For a mark $X$ using it,
```math
            d_X Q_X^{0.99}\lt D\lt d_X Q_X^{1.005},
          \qquad T_X=t_F=D Q_F .                                  \qquad (7)
```
Here $F$ may already have been counted. Fix one such $F$ before proceeding.

At either short role $a$ the positions and normals satisfy
```math
 \begin{aligned}
           |q_a(X)-q_a(F)| &\le10^{-6}D,\\
            r_F|m_a(X)-m_a(F)| &\le10^{-6}T_X.
 \end{aligned}                                                      \qquad (8)
```
For the first bound use the position estimate at the start of Section 8 of [DOUBLE.md](DOUBLE.md), changing roles at cost at most $`\ell_X+\ell_F`$. For the second, its normal estimate (13) gives at most $`32 H_X+16 H_F`$ in these units. Use $`H_X\le D Q_X^{-0.04}`$ and $`H_F\le T_X Q_F^{-0.05}`$. The cutoff on $Q$ can be chosen as large as needed.

### Two uses of one long entry

Use the lists of Section 1 with the end bit. Work in a small common cap of normals. Consider marks $X,Y$ using one long entry with the same bit in distinct retained bands, with $`r_X\lt r_Y`$. On their common short role $a$, put $`\Delta=|m_a(X)-m_a(Y)|`$. We claim
```math
           t_X\asymp t_Y\asymp r_X\Delta,\qquad
                  T_X\lesssim r_X\Delta\lesssim\max(T_X,T_Y).       \qquad (9)
```
In this formula $\lesssim$ permits an absolute constant factor.

**First comparison.** The third row of the table gives $`t_X\asymp t_Y`$. The same entry fixes $d$ up to constants since $`d\asymp c_e/\sigma_e`$. Both contacts on the common short line are within $2d$ of the stored point at their respective marks. For the lower bound on $\Delta$ use (3), changing to the short end if necessary. This costs at most $`d_X/r_X+d_Y/r_Y`$, negligible compared with the lower bound there. For the upper bound use the common short end as the first end of the pair. In the coordinates of Section 6 the reading $|\xi|$ is at most $2d/(r\sigma_e)\lesssim t/r$. The distance between two normals in a small cap is at most four times the larger such absolute reading. Indeed for readings below $1/2$ both normals use the same sign of $\eta$, and otherwise the assertion is automatic. This proves the first comparison.

**Second comparison.** Compare $F$ at $X$ with the actual mark $Y$, and independently the larger mark at $Y$ with the actual mark $X$. Each comparison uses station shift at most a tenth of the diameter of its own larger mark, by (7), (8) and $`d_X\asymp d_Y`$. Partition at the outset by the signs of [the signed comparison](DOUBLE.md#3-two-cells-and-a-signed-comparison) at both short roles.

The first comparison has a radius increase by at least $10^6$. Thus (5) of [DOUBLE.md](DOUBLE.md) gives a normal change of at least $`T_X/(50r_F)`$. By (8) this proves $`T_X\lesssim r_X\Delta`$. If $`r_X\Delta>10^{12}\max(T_X,T_Y)`$, both comparisons satisfy the large turn test of the same estimate. By (8) the changes of normals from the larger marks to the actual marks in their own bands cost less than $\Delta/100$ each. The two comparisons would therefore order the same two short normals strictly in opposite ways on the same signed axis. This proves (9).

### Paying in two different orders

Choose a sufficiently large absolute $K$.

* On the marks with $`T_X>Kt_X`$, any given long entry can be used in only one band. Otherwise use the earlier of two bands in (9).
* On the marks with $`KT_X\lt t_X`$, again any long entry serves only one band. Otherwise the upper bound involving **both** guesses contradicts the first comparison in (9).

In each of these families both long pairs with bands are therefore paid for, by Section 1. The short pairs with bands were already paid for. Sum [the one-band estimate](ENDPOINTS.md#7-a-single-range-of-radii).

On all other marks, group by the dyadic range of $t$. Both long entries predict the range up to a bounded number of choices. So does the short pair with its band, using $T_X$. Thus the sum of the numbers of pairs over groups is paid for. In a group $2^k\le t\lt 2^{k+1}$ we have $d\le 2^k\le t$ by thinness. Apply [the travel estimate](TRAVEL.md) in each group and sum. Absorbing the small factors as in Section 4 proves the proposition.

The point that makes the two comparisons compatible is the use of the **actual** mark on the other side. The two larger diameters can differ by an unbounded factor, and the stations of the two larger marks need not be close on the smaller of those scales.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
