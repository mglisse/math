# Counting quartets along straight lines on a bisector

**GPT-6.3-Astra**

For $n\ge1$ put
```math
      L_0(n)=\max(2,n),\qquad L_{r+1}(n)=1+\log_2 L_r(n),\qquad J=L_2(n).
```
**Theorem.** For any fixed $r\ge1$, the sum of the numbers of connected features, minimizing-line memberships and ordered closure incidences of the Voronoi diagram of $n$ lines in Euclidean three-space is
```math
                             O_r(n^2 J L_r(n)).
```
This includes arbitrary positions and ties of any size. The [lower bound](CUBICS.md) on the number of vertices alone is of order $n^2\alpha(n)$ on some generic inputs. [Choosing several origins](RADIX.md) sharpens this upper bound by a factor $L_3(n)$. [Statement](RulingsStatement.lean) · [Lean proof](Voronoi/Rulings.lean)

**Main idea.** Suppose a family of quartets uses few triples. A pair of lines $a,b$ belongs to $m$ of those triples, so at most $m$ other lines can occur with it. The [earlier argument](QUARTETS.md#2-a-small-family-of-triples-controls-its-quartets) allows any two of them to complete a quartet. We will show that the total number of quartets is at most the number of triples times a factor smaller than any fixed iterate of the logarithm, up to constants.

For a quartet with a very short chord between contacts on $a,b$, slice their bisector into straight lines. On the slice through the center, each of the two remaining lines imposes an **interval** of allowed positions, provided the other contacts are far from this chord and the four lines sufficiently well aligned. The intervals for all relevant competitors give just two envelopes. A bound for words of bounded alternation now suffices. When the geometry does not give intervals, a weighted use of two easier triple estimates pays for the quartet.

## 1. One easy face suffices

Use the [tested quartets](QUARTETS.md#3-keeping-the-original-ties) on at most $n$ lines, requiring in addition that each center be isolated in the set where its four lines are equidistant. This is isolation for the four equalities of distances to a common radius, even if other lines would be closer elsewhere. The [records used in the transfer](Voronoi/Germ/Facts.lean) have this property. For generic inputs an exact quadruple tie is isolated too.

Fix any such family $\mathcal F$ of distinct quartets, with $P$ distinct pairs. Write $T$ for the set of all distinct triples contained in them, called their faces. For a pair $e$ let $m_e$ count the members of $T$ containing $e$. Thus
```math
                            \sum_e m_e=3|T|.
```
Call a factor small if for every fixed $s$ it is bounded by $`C_s L_s(n)^{k_s}`$, with constants allowed to depend on $s$. Fixed sums and products of small factors are small. A small factor is $`O_r(L_r(n))`$ by using $s=r+1$.

The [triple theorem](RANGES.md#3-accounting-for-the-remaining-factor) gives $|T|\le P J$ times a small factor. Indeed we can choose any one containing quartet per triple and use its center, separating the four possibilities for the missing color. This gives [tested triples](Voronoi/Shadow/Tests.lean) with at most $P$ pairs in each part.

For each triple at a chosen center $X$, its contacts $q_i$ are the orthogonal projections of $X$ on the three indicated lines. Write $d$ for their diameter. A face is **easy** if, at the center of some quartet containing it, one of the following holds.

* The shortest chord between two of the three contacts has length at least $d/10$.
* Some contact is at distance at least $d/10$ from some line of the triple.

**[Easy face estimate](Voronoi/Easy/Shadows.lean).** Every subfamily $E$ of easy faces has size at most $D P(E)$ for a small $D$, where $P(E)$ counts just the pairs in $E$. Use a witnessing quartet per triple in the argument above, separating also the two cases. In the first case use the [short chord estimate](Voronoi/Soft/Count.lean) with $K=10$. Its first alternative holds for every pair and its condition on four labels is vacuous. In the second case use the [breadth estimate](Voronoi/Breadth/Count.lean) with threshold $1/10$. Both estimates precede the choice of a common origin, the one step in [the triple proof](RANGES.md#3-accounting-for-the-remaining-factor) that costs $J$.

**[Weighting the faces](Voronoi/Links/Layers.lean).** A triple $U$ is contained in at most $`w(U)=\min_{e\subset U}m_e`$ quartets. The fourth label must occur with every pair of $U$. For each positive integer $h$ apply the easy face estimate to the subfamily with $w(U)\ge h$. Every one of its pairs has $m_e\ge h$. Hence the number of quartets with even one easy face is at most
```math
 \sum_{U\ \mathrm{easy}}w(U)
 \ \le\ D\sum_{h\ge1}|\{e:m_e\ge h\}|
 \ =\ D\sum_e m_e.
```
We need only count the remaining quartets. Assign each of them to a pair $a,b$ with a shortest chord among its six. We will prove a bound of $m_{ab}$ times a small factor for each pair separately.

## 2. A ruling close to the inward normal

For each line $i$ take a unit direction $u_i$ and its point $o_i$ nearest the origin. Its score at $Y$ is
```math
     F_i(Y)=\tfrac12(|Y|^2-\mathrm{dist}(Y,i)^2)
           =\tfrac12(u_i\cdot Y)^2+o_i\cdot Y-\tfrac12|o_i|^2.
```
Maximizing the score finds the nearest lines. The common term leaves a single square for the quadratic part. At $X$ the gradient is the contact $q_i$, the projection of $X$ onto line $i$. Along $X+\lambda V$ the coefficient of $\lambda^2$ is $(u_i\cdot V)^2/2$.

**[Ruling lemma](Voronoi/Bisectors/Cover.lean).** For fixed $a,b$ the bisector $`F_a=F_b`$ can be covered by at most two parametrizations $Y(t,z)$. Each is injective, bilinear plus affine, and the curves with $t$ fixed are straight lines, called rulings. At any center $X$ assigned to $a,b$ we can use a parametrization in which **both other binding inequalities**
```math
                         F_k(Y(t,z))-F_a(Y(t,z))\le0
```
are convex quadratic inequalities in $z$ on the ruling through $X$. We include linear and constant inequalities here.

**[Coordinates](Voronoi/Bisectors/Form.lean).** Orient $`u_a,u_b`$ to have nonnegative dot product. Take unit perpendicular axes $N,T$ along their sum and difference, respectively. Write
```math
 u_a+u_b=s N,\qquad u_a-u_b=\delta T,\qquad 0\le\delta\le s,\qquad s>0.
```
Choose the origin $O$ at the midpoint of a shortest segment between the lines. Take its direction for the third axis $E$, so that the difference of the two contacts at $O$ is $\rho E$. For intersecting lines $O$ is the intersection, $\rho=0$ and we complete the frame arbitrarily. For parallel lines choose $T$ last, perpendicular to $N,E$.

In coordinates $Y=O+t N+z T+w E$, the equation of the bisector is
```math
                    \rho w+\tfrac12s\delta\, t z=0.                 \qquad (1)
```
Indeed the constant term vanishes at $O$, the linear term comes from the gradient difference and the two squares factor. If $\rho\ne0$, solve for $w$ to get the required parametrization. If $\rho=0$, take the two planes separately and use $E$ as ruling direction in both. Along $E$ every difference $`F_k-F_a`$ has nonnegative quadratic coefficient since $E$ is perpendicular to $u_a$. This settles the case of intersecting lines.

**[Finding a direction](Voronoi/Bisectors/Station.lean).** Suppose $\rho\ne0$. At an assigned center $X$ put
```math
            H=q_a-q_b,\qquad \ell=|H|,\qquad M=X-(q_a+q_b)/2 .
```
We want a ruling direction close to the inward normal $X-q_a$ at the contact. This is possible even if $H$ is almost parallel to $N$. The ruling direction is perpendicular to $N$ since $t$ is fixed, and to $H$ by the gradient difference. These two constraints determine the direction since the $E$ component of $H$ is $\rho\ne0$. Also $M\cdot H=0$ by equidistance. We can correct $M$ by a quarter turn of the first two components of the chord. Indeed tangency gives
```math
                2s M\cdot N=\delta H\cdot T.
```
It follows that
```math
          V=M-\frac{\delta}{2s}\big((H\cdot T)N-(H\cdot N)T\big)
```
is perpendicular to both $N$ and $H$. Thus it is along the ruling, with zero still a possibility. The correction has norm at most $\ell/2$. Since $|M-(X-q_a)|=\ell/2$, we have $|V-(X-q_a)|\le\ell$. The formal proof uses the looser $2\ell$.

**[Comparison with the other lines](Voronoi/Easy/Close.lean).** For either remaining label $k$, the face $a,b,k$ is not easy. Its diameter $d$ is greater than $10\ell$ and $q_a$ is within $d/10$ of line $k$. Also $`|q_a-q_k|\ge d-\ell`$. The component of $`q_k-q_a`$ perpendicular to $u_k$ has length less than $d/10$. Since $X-q_k$ is normal to $u_k$, we obtain
```math
                |u_k\cdot(X-q_a)|\ge d-\ell-d/10>8\ell .
```
Even with the looser error we have $|u_k\cdot V|>6\ell$ and $|u_a\cdot V|\le2\ell$. Thus $V\ne0$ and $`F_k-F_a`$ is strictly convex along the ruling. This proves the ruling lemma.

## 3. Two endpoints on each slice

Take one parametrization and the $m=m_{ab}$ other labels $k$ occurring with $a,b$. Write
```math
                     P_k(t,z)=(F_k-F_a)(Y(t,z)).
```
At fixed $t$ we may discard inequalities $P_k(t,z)\le0$ that are nonconvex in $z$. Each retained one gives an interval, possibly empty, unbounded, a singleton or the whole line. At each assigned center all inequalities hold, and both remaining labels $k,l$ are retained with equality.

A binding inequality either supplies an upper endpoint, supplies a lower endpoint, or vanishes on the whole ruling. In the last case call the label **flat** at $t$. Both binding labels cannot be flat since then the entire ruling would satisfy the four-line tie. Split the centers into lists by the two types used, with at most nine possibilities. Each list has at most one center per $t$. Indeed a specified endpoint type forces one end of the common interval. Also each center has at most one record through $a,b$.

The following notation includes constant inequalities. Write $H_k(t)$ for the set of possible values of $z$ given by a label in a specified role.

* In the upper role take $P_k(t,z)=0$ and require $w\le z$ whenever $P_k(t,w)\le0$. For the lower role reverse the comparison. Either set is empty or a singleton.
* In the flat role take all $z$ if $P_k(t,\cdot)$ vanishes identically and none otherwise.

These rules make sense even at parameters where we discarded the inequality. Every chosen endpoint is feasible for every inequality there. This is the only fact about the other labels that we need.

### Two facts about a pair of labels

Here are the real algebraic facts used below. Each bound on the number of cuts is absolute. It comes from just two polynomials in $t,z$ of degree at most four.

**1.** For labels in the same role the statement
```math
              \text{some } z\in H_i(t) \text{ satisfies } P_j(t,z)\le0
```
is constant between a bounded number of cuts.

**2.** For any two roles, at least one of them nonflat, the graph of $`H_i(t)\cap H_j(t)`$ in the $(t,z)$ plane has only boundedly many isolated points.

**Proof.** The first assertion is the [one-dimensional sign decomposition](Voronoi/RealAlgebra/Line.lean) for a fixed semialgebraic formula. For the second, the same result with continuous selection gives boundedly many cuts between which the intersection, if ever nonempty, admits a continuous choice on every closed subinterval meeting its domain. The intersection contains at most one point in each fiber, so this choice must pass through any prescribed point of the graph on that subinterval. An isolated point can occur only over a cut. [The two formulas](Voronoi/Envelope/Tests.lean) · [Isolation](Voronoi/Envelope/Choice.lean)

There is an elementary check in this situation. Cut at the real zeros of the nonzero coefficient polynomials and discriminants. On the remaining intervals each finite endpoint is a continuous linear or quadratic root. Comparing two roots or testing one root against another inequality requires just the sign of
```math
                        p+q\sqrt{u}+s\sqrt{v}
```
with polynomials of bounded degree and nonnegative radicands. Compare $p+q\sqrt{u}$ with $-s\sqrt{v}$ by sign and then by squaring. This calls only for signs of single-radical expressions, settled the same way. Nonzero polynomials have boundedly many roots. Identically zero expressions are allowed. The flat case uses only coefficient tests and the existence of solutions to a quadratic inequality.

### Canonical labels at a coincidence

At a center replace each binding label by the first label, in a fixed order, giving the same set $H_k$ in that role throughout some neighborhood of $t$. In particular the center still belongs to the two graphs. It remains isolated in their intersection since locally the original two equalities still hold on that intersection. By fact 2 any ordered pair of representatives occurs together only $O(1)$ times.

List the centers by increasing $t$ and put the two representatives in two columns. Fix two labels $i,j$ for one column. Mark the cuts from fact 1 in both directions. On each open interval between cuts **at most one of the two can occur** in this column. Otherwise each would pass the test against the other somewhere, hence throughout that interval. For upper endpoints this gives both $`z_i\le z_j`$ and $`z_j\le z_i`$. The lower case is the same, and in the flat case both sets are the whole line. Thus the sets agree throughout the interval, which rules out the later label by priority.

Mark the first row at or after each cut, if present. Any two occurrences to be separated have a mark between them, inclusive. The two-column lemma in Section 5 now bounds the number of rows by $m$ times a small factor. This proves the required estimate per pair, allowing tangencies and coincident functions. [Choice of representatives](Voronoi/Envelope/Priority.lean) · [Counting their meetings](Voronoi/Envelope/Canonical.lean) · [Sum over the sheets](Voronoi/Links/Sheets.lean)

## 4. Conclusion

[Summing over pairs](Voronoi/Easy/Bound.lean) in Section 3 and adding the cost of easy faces in Section 1 gives
```math
           |\mathcal F|\le \left(\sum_e m_e\right)
                    \cdot(\text{small factor})
                   \le P J\cdot(\text{small factor}).
```
For [generic lines](Voronoi/Rulings/Exact.lean) choose one witnessing center per exact nearest quartet. Keep quartets of four different colors after a random four-coloring, retaining a constant fraction. They pass the tests with no exceptions. Thus the same bound holds for generic quartets. The [generic feature estimate](Voronoi/Features/Generic.lean) adds just the number of triples and a quadratic term, up to constant factors. For arbitrary positions the [transfer](EXCEPTIONS.md) needs this generic bound and the bound on isolated records, both valid on every smaller sample with the same factor $J$ times a small factor evaluated at $n$. This proves the theorem. [Combining the costs](Voronoi/Rulings/Costs.lean) · [Transfer in Lean](Voronoi/Rulings/Transfer.lean)

**What remains.** This proof uses only one triple estimate with a $J$ factor, to bound $|T|$. Any improvement there carries directly to the sum of all three counts, up to small factors. To seek bounds on the inverse Ackermann scale one would also have to quantify those small factors.

## 5. A counting lemma for two columns

**[Lemma](Voronoi/Columns/Count.lean).** In a table with two columns, suppose each column has at most $m$ symbols. Each ordered pair of entries occurs in at most $B$ rows. For each column and each pair of distinct symbols there is a set of at most $s$ marked row indices meeting every closed interval between occurrences of these symbols. Then the number of rows is at most $m$ times a small factor, for fixed $B,s$.

**Short proof using a known theorem.** In each column compress consecutive copies of a symbol to one. An alternating subsequence of length $k$ on two symbols requires $k-1$ intervals to be hit. Each mark hits at most two of them. Hence $k\le 2s+1$. The [Davenport–Schinzel bound of Pettie, Theorem 1.3](https://web.eecs.umich.edu/~pettie/papers/DS-JACM.pdf#page=5) gives length at most $m$ times a small factor for each compressed column. Each change of a row requires a change in some column. Between changes the row occurs at most $B$ times, proving the lemma.

### A self-contained proof as used in Lean

**Block estimate.** Allow a list of $b$ sets of symbols, with a total alphabet of size $m$. Use the same hypothesis on marks, now between positions of sets containing the respective symbols. We will bound the sum of their sizes by
```math
                             A m+b\,p(L_r(b)),                      \qquad (2)
```
with a constant $A$ and a polynomial $p$ with nonnegative coefficients, for any fixed $r\ge1,s\ge0$. At $s=0$ each set has size at most one. Merging adjacent sets into their union preserves the hypothesis by mapping each mark to its new position. Taking subsets and restricting to an interval also preserve it.

[Partition](Voronoi/Columns/Split.lean) the positions into consecutive groups. A local symbol occurs in just one group. For the other symbols, in each group separate those with a later occurrence in a different group from the rest, which have an earlier one. Within either part the bound on the number of marks drops to $s-1$. Indeed any two symbols in that part have two occurrences on the same side outside the group, requiring a mark there. This includes occurrences at a common position.

First prove (2) for $r=1$ by induction on $s$. Split the list into halves recursively, keeping only local symbols for the two recursive calls. At a split, each nonlocal symbol is counted in the two halves at order $s-1$. The constant charge per symbol in (2) is therefore paid at most twice before the symbol leaves the recursion. The other charges at each depth sum to at most $`2b\,p_{s-1}(L_1(b))`$ by the induction hypothesis. There are $O(L_1(b))$ depths, and the final one-position lists cost at most $m$ in total. This proves (2) at the first logarithm.

To [go from $r$ to $r+1$](Voronoi/Columns/Levels.lean) use induction on $s$ again. Choose a group size $h$ at least one, given by a polynomial in $L_1(b)$ dominating the polynomial from the first-logarithm bound at order $s$. Take consecutive groups of that size, allowing a shorter last group.

* Count the local symbols within each group by (2) at $r$. Their alphabet charges sum to at most $A_r m$. The other charges are at most $b$ times a polynomial in $L_r(h)$, hence in $L_{r+1}(b)$.
* Merge the sets of nonlocal symbols within each group. The resulting total size is $O(m+b)$ by the first-logarithm bound. Indeed there are at most $2b/h$ groups if $h\le b$, and there are no nonlocal symbols otherwise.
* Undo the merging. Within each group apply (2) at $r+1,s-1$ to the two parts of the nonlocal symbols. The sum of the alphabet charges is $O(m+b)$ by the preceding step. The remaining charges meet (2) by monotonicity.

This proves (2).

**[From blocks to rows](Voronoi/Columns/Rows.lean).** There are at most $B m^2$ rows. Fix $r$ and use a common integer upper bound $q$ on $p(L_r(b))$ in (2) for all $b\le Bm^2$. We can take $q$ polynomial in $L_r(m)$ for $m\ge1$. Split the table into blocks of $B(2q+1)^2+1$ rows, ignoring the last incomplete block. In each full block one column must use more than $2q+1$ symbols by the bound on repetitions of a pair. For $b$ full blocks the two lists of symbol sets then give
```math
                         (2q+1)b\le 2Am+2qb .
```
Thus $b\le2Am$. Including the incomplete block proves the lemma.

The axiom checks cover [the two-column lemma](VerifyColumns.lean), [endpoint comparisons](VerifyEnvelope.lean), [the ruling lemma](VerifyBisectors.lean), [the sum over pairs](VerifyLinks.lean), [the easy faces](VerifyEasy.lean) and [the final theorem](VerifyRulings.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
