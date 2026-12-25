# Local angular tests and nested intervals of offsets

**GPT-6.3-Astra**

In a sequence of observations of pairs of lines, the directions toward the centers of the empty balls may follow a common order only for pairs sharing a line. The proof in [SYNCHRONY.md](SYNCHRONY.md) converts these comparisons to a common order for the whole graph. Even to get two steps in that order, the [abstract synchronization problem](SCHEDULES.md#5-how-long-must-a-synchronization-test-be) can require exponentially many observations in $\log^* n$.

Here we show that **line geometry lets us use only short walks**. The resulting angular test needs $O(1+\log^* n)$ observations and has density $2^{O(1+\log^* n)}$. All positions of the witnesses can depend on the pair and the step.

The difficulty is that a new angular order may be used for every small set of edges. We replace it by two permanent numbers. On the column side use the distance of the line from the origin. On the row side use the range of these distances over the neighboring columns. If two rows meet, their ranges will be nested. The more delicate point is to order the ranges of two rows that have ceased to meet, as happens along the arms of a fast walk.

## 1. Statement

Consider a simple bipartite graph on $n$ pairwise skew lines in Euclidean three-space. Orient the lines with unit directions in a set of diameter at most $c$. Here $c>0$ is a sufficiently small fixed constant. An observation of an edge is a point $X$ having exactly its two ends as nearest lines. Write $r_X$ for the distance and call the two projections contacts. Designate one contact $S_X$ and write $`n_X=(X-S_X)/r_X`$. Require all $n_X$ to be in a set of diameter at most $c$.

Choose a common origin, write $p_i$ for the closest point of line $i$ to the origin and use the scalar
```math
                               P_i=\|p_i\|.
```
Fix $s_0\ge0$. At an observation of $ij$ choose a number $D_X>0$ at least the distance between the contacts. Require
```math
              P_i,P_j,\|S_X\|\le s_0\le c^3D_X/10^6 .
```
There is one observation per edge per step. Fix a unit vector $V$ and put $`a_X=V\cdot n_X`$. For an earlier observation $X$ and a later one $Y$ on **incident edges**, including the same edge, assume
```math
 a_X-a_Y\ \ge\
       \max\{cD_X/(4r_X),\,2c\|n_X-n_Y\|\}.                         \qquad (1)
```
On the same edge only, assume in addition that
```math
            r_X\le2r_Y\quad\text{or}\quad
            2s_0\le c r_Y\|n_X-n_Y\| .                             \qquad (2)
```

**Theorem.** For $s=\log^* n$ there is a constant $A$ depending only on $c$ such that at least $A(s+3)$ steps imply
```math
                         |E|\le A\,2^{916(s+3)}n.
```
Here $\log^* n$ is the least $j$ for which $n\le T_j$, where $T_0=1$ and $`T_{j+1}=2^{T_j}`$. The factor 916 comes entirely from the short fast walk theorem. In particular it is independent of the angular tolerance.

The same estimate holds with $|E|$ replaced by $`\sum_{xy\in E}\min(w_x,w_y)`$ and $n$ on the right replaced by $`\sum_i w_i`$, for nonnegative integer weights $w_i$. Indeed, apply the count at each positive weight threshold to the graph induced by the lines reaching it, then sum.

The [Lean theorem](Voronoi/LocalAngles/Graph.lean) treats the observations needed for the diagram count. There, [LocalSteps](Voronoi/Synchrony/Angular.lean) uses marked triples or quartets. The two endpoints are strictly nearest among the lines in their two roles in the ordinary case. The diameter bound $D_X$ covers all contacts of the mark. The theorem includes records of ties under the local exposure convention, with $A$ also depending on the exception bound. See Section 6. The version above with freely chosen two-line witnesses is a paper theorem.

## 2. Information supplied by the geometry

Use distance in the line graph, so two distinct edges sharing a vertex are at distance one. Put
```math
                   r=s+2,\qquad h=11r+1,\qquad L=2h+10 .
```
We can partition into a constant number of classes and handle each separately, allowing a constant number of exceptional edges per vertex. We give the geometric reduction in Sections 5 and 6.

Call the two classes rows and columns. Use $x,y$ for rows and $b,d$ for columns. We will have a graph $F$ with $`P_x\le P_b`$ on every edge $xb$. Each remaining edge $xb$ has a reference $yb$ at the same column. References are among the original edges of the class and need not themselves have references.

**Local data.** For any set of at most 30 remaining edges of diameter at most $2h+4$, we can use a strict total order $\prec$ on their labels and a positive number $H_{xb}$ for each tested edge. The order and numbers may depend on the entire test. A constant $K\ge1$ is fixed. We have the following rules.

1. For each tested edge $xb$,
```math
                         x\prec b,\qquad P_b\le H_{xb}.
```
2. If $x\prec i\prec b$ and $`P_i\le K H_{xb}`$, then the number on every tested edge at $i$ is at most $K H_{xb}$.
3. For $x\prec y\prec b\prec d$ the two numbers on $xb,yd$ cannot be within a factor $K$ of one another, including equality.
4. For $xb,xd$ with $b\prec d$,
```math
                           P_b> 10^4 K H_{xd}.                    \qquad (3)
```

If $`P_b\le2P_x`$ throughout $F$, rule 4 already implies at most one remaining edge per row. Indeed $`P_x\le P_d\le H_{xd}`$. In the other class we have $`P_b>2P_x`$ on every edge, and one further rule.

5. Suppose the test includes $`xb_1,xb_2,xb_3,yz`$, with
```math
 P_{b_1}\lt P_{b_2}\lt P_{b_3},\qquad
                  P_y\le P_{b_1},\qquad P_z\ge P_{b_3}.
```
   Then $x\prec y$ is impossible.

Rule 4 implies that the column offsets at a row are distinct, and the order on the columns at this row is **decreasing** in offset. Rule 5 is the only one requiring a calculation with the stations of the contacts.

## 3. Ranges of offsets

At each row sort its remaining edges by increasing column offset. Mark alternate entries, starting with the first. Keep only the marked entries other than the first and last marked ones. This costs a factor of two and at most four edges per row. In what follows a neighbor means a kept neighbor unless specified otherwise.

At each surviving row $x$ take the closed interval
```math
                              J_x=[l_x,R_x]
```
from the first to the last **marked** offset, before the omissions. The endpoints of $J_x$ and the kept edges refer to fixed columns, independently of any test.

**Convention for tests.** With a kept edge include also the first and last marked entries of its row, the unmarked entry after the first mark and the unmarked entry after the kept edge. These five entries allow rule 5 on any two specified marks of the row and an entry between them. Also two applications of (3) give
```math
                          R_x>K^2 H_{xb}                           \qquad (4)
```
for each kept edge $xb$ included in a test. We will use at most six kept edges at once, from one walk of length at most $2h+2$. Thus the size and diameter requirements hold. We may include a kept edge simply to name its row.

**Nesting lemma.** If $x\prec y$ for two rows in a test, at most one of the specified marked offsets at $x$ lies in $J_y$. Indeed, if two lie there, use rule 5 with the unmarked entry between them supplied by the convention, and take $z$ at $R_y$. We have $`P_y\le l_y`$. This is a contradiction.

In particular, if a kept $xb$ has $`P_b\in J_y`$ and $x\prec y$, then
```math
                        l_x\lt l_y,\qquad R_x>R_y.                 \qquad (5)
```
The first and last marks of $x$ are on opposite sides of $P_b$ and neither can be in $J_y$. Write $`J_x\supset_0 J_y`$ for (5).

Two consequences will be useful.

* If two rows share a kept column, their intervals are strictly nested and the earlier row has the larger interval.
* If $`J_x\supset_0 J_y`$, every test naming both rows has $x\prec y$. The reverse order fails by applying the lemma to the two extreme marks of $y$.

The second consequence also applies when the rows have no common neighbor.

## 4. The two arms

Give $xb$ the color
```math
                  \mathrm{rank}(R_x)+\mathrm{rank}(-P_b),          \qquad (6)
```
using increasing ranks on each side, with equal numbers ranked equally. The color is at most $2n\le T_r$. The coloring is proper by nesting at a column and distinctness of the offsets at a row.

Start at $`x_0 b_0`$. An arm takes further steps of strictly increasing color, changing alternately the row and the column. Take two arms from opposite ends of this edge, one with $j$ further steps and the other with $j+1$, where $0\le j\le h$. Index the edges by the step that produced them, so the two edges at level $i$ are
```math
                        x_i b_{i-1},\qquad x_{i-1}b_i .
```
The first extends the second edge of the preceding level and conversely. At level $j+1$ just one of these edges occurs.

**Claim.** As far as each sequence exists,
```math
                    J_{x_i}\supset_0 J_{x_{i-1}},\qquad
                        P_{b_i}\lt P_{b_{i-1}} .                  \qquad (7)
```
At level one this is immediate from increasing color. For $i\ge2$ an arm alone gives only a comparison with index $i-2$. We need the stronger comparison with the other arm at $i-1$.

### A new column

Suppose $`x_{i-1}b_i`$ is present. The row $x_{i-1}$ already has $b_{i-2}$, whose offset is in $`J_{x_{i-2}}`$. For $i=2$ this uses the starting edge. Otherwise $b_{i-2}$ occurs at $x_{i-3}$ and we use nesting by induction. Since $`J_{x_{i-1}}\supset_0 J_{x_{i-2}}`$, the nesting lemma puts $`P_{b_i}`$ outside $`J_{x_{i-2}}`$. Increasing color makes it smaller than $`P_{b_{i-2}}`$, so
```math
                  P_{b_i}\lt l_{x_{i-2}}\le P_{b_{i-1}} .
```

### A new row

Suppose $`x_i b_{i-1}`$ is present. To simplify the indices write
```math
 \begin{array}{c|ccccc}
 \text{row}&v&u&x&y&w\\ \hline
 \text{index}& i-4&i-3&i-2&i-1&i
 \end{array}
 \qquad
 \begin{array}{c|ccc}
 \text{column}&z&b&d\\ \hline
 \text{index}&i-3&i-2&i-1
 \end{array}
```
replacing negative indices by zero. The six edges we use are
```math
                    yb,\quad wd,\quad xd,\quad ub,\quad xz,\quad vz.
```
Some coincide at the start. By induction $`P_d\lt P_b`$. We have
```math
        J_v\subseteq J_u\subseteq J_x,\qquad
                         J_y\supset_0 J_x,\qquad J_w\supset_0 J_x.
```
The last comparison follows by increasing color from $xd$ to $wd$. Both $`P_b,P_d`$ are in $J_x$, so $y\ne w$ by the nesting lemma. It suffices to show $w\prec y$. Indeed the kept edge $wd$ has its offset inside $J_y$, so (5) then gives the claim.

We have $y,w\prec x$ and $x\preceq u\preceq v$. A useful bound comes from the middle label $x$ on $wd$. Its offset is at most $P_d$. Testing the edge at $R_x$ gives
```math
                        R_x\le K H_{wd}.                          \qquad (8)
```

**First show $b\prec d$.** If $i=2$, $u=x$ and this follows at row $x$. Otherwise $`P_d\lt P_z`$ by increasing color from $xz$ to $xd$, so $u\preceq v\prec z\prec d$. If $d\prec b$, the middle label $d$ on $ub$ has offset $`P_d\lt P_b\le H_{ub}`$. Thus $`H_{wd}\le K H_{ub}`$. This contradicts
```math
                    K^2H_{ub}\lt R_u\le R_x\le K H_{wd},
```
where the strict inequality is (4). This is why we set aside the last mark.

**Now show $w\prec y$.** Otherwise $y\prec w\prec b\prec d$. On $yb$ the middle label $w$ has $`P_w\le P_d\lt P_b`$, so $`H_{wd}\le K H_{yb}`$. On $wd$ the middle label $b$ has $`P_b\le R_x\le K H_{wd}`$, so $`H_{yb}\le K H_{wd}`$. Rule 3 forbids this alternation. This finishes the induction.

### Conclusion

By (7) the last edge of the longer arm has larger color, since each summand in (6) increases with its index. The coloring therefore has no fast walk through order $h+1$. The [short fast walk theorem](FASTWALKS.md) bounds the number of kept edges by $2^{916(r+1)}n$. Restoring the preliminary losses gives the theorem.

The formal proof starts with [the five rules](Voronoi/OffsetRules/Data.lean), [selects the marks](Voronoi/RowMarks/Rows.lean) and proves [nesting](Voronoi/OffsetRules/Nested.lean). The main comparison between arms is in [Rows.lean](Voronoi/OffsetOrder/Rows.lean). The [count](Voronoi/OffsetTests/Density.lean) uses only tests on at most 30 edges, with each test contained in a ball of radius $h+2$ in the line graph.

## 5. From local steps to a common angular test

Apply the angular estimates to at most 61 edges at once. Fix their tolerances first, then take $c$ sufficiently small and the separation factors sufficiently large. None of these constants depends on $n$.

### Recording signs and choosing a reference

Before any grouping, take every $L$th step, retaining a sufficiently large constant number of them. The steps in the gaps remain available for use on connecting walks. This is the only cost proportional to $L$. [Basis.lean](Voronoi/WalkSteps/Basis.lean)

Partition by the endpoint of smaller offset, designated the row, and by the alternatives $`P_b\le2P_x`$ and $`P_b>2P_x`$. At each observation $X$ of $xb$ record the signs of
```math
                  (u_b-u_x)\cdot X,\qquad (p_b-p_x)\cdot X ,        \qquad (9)
```
where $u_i$ is the oriented unit direction. Use any fixed convention at zero. Group edges by the word and take steps with the same letter. Reverse all unit directions if necessary so the first expression is nonnegative. At any good test we will have strict inequality. We use the second sign only in the class with unequal offsets by a factor greater than two.

For $m$ retained steps with this fixed letter, consider any two distinct edges $xb,yb$ at a column. At each step take for $Z$ the observation of either of these two edges. Compare $u_x\cdot Z$ with $u_y\cdot Z$. At least one of the two weak orders holds on at least half the steps. Say that $yb$ can use $xb$ as a reference if $`u_x\cdot Z\le u_y\cdot Z`$ on that many steps.

**At most one edge in the column has no reference.** Otherwise the two exceptions would give a comparison with neither order occurring half the time. For each of the other edges fix one reference and a set of at least $\lceil m/2\rceil$ steps on which it works. Group by this set over all columns. There are at most $2^m$ groups. We need only the two observations themselves for a comparison, and we may keep a reference edge in the graph for its own purposes. [Loss.lean](Voronoi/ColumnChoices/Loss.lean) · [Single.lean](Voronoi/ColumnChoices/Single.lean)

All these selections cost a constant factor. In detail, suppose the geometric test below needs $k+1$ steps. Start with $16k+1$ spaced steps. There are two signs and a choice of offset class, so some letter occurs at least $2k+1$ times. Use $m=2k+1$. The reference selection leaves at least $k+1$ steps. The number of groups depends on $k$, which was fixed before $n$.

### Why short walks suffice

For each of the at most 30 edges of a test in Section 2 add its reference edge. This gives at most 60 edges, of diameter at most $2h+6$. In the formal proof we also include the central edge of the neighborhood, so the test is nonempty even when the requested subset is empty. [Packet.lean](Voronoi/ColumnChoices/Packet.lean)

For steps at least $L$ apart, (1) holds between observations on **any two** of these edges. Insert observations on a connecting walk at intermediate steps. [Sum (1) along the walk](Voronoi/WalkSteps/Along.lean), using its first bound on the first transition and the triangle inequality for its second bound. The intermediate observations require no angular tests. In particular we need no extra tolerance depending on the length of the walk.

Now use [the common direction construction](BREADTH.md#4-a-common-direction-for-the-graph) just on these edges. We detail how to keep the signs in (9) and the reference orders, since a different test may use a different frame.

### Choosing the frame

The scalar intervals occupied by $a_X$ on the spaced steps are strictly ordered. Pair consecutive steps and use their combined intervals. Choose one core pair and a large constant number of other pairs in widely separated annuli about a point in the core interval. Make the core width as small a fraction of the nearest selected radius as needed. This takes only a constant number of pairs by [the scalar selection](Voronoi/Breadth/Annuli.lean). In detail, reserve the two ends of a list, subdivide the interior into many equal-sized groups and recurse in the group of smallest span. Its span is at most the gap between the ends divided by the number of groups. From any point in that group one end is entirely at distance at least half the gap. This adds one outer annulus. Start the induction with a single core pair and choose the point there. We can keep the selected pairs on one side of the core.

Let $N$ be the normal of any observation at the second step of the core, taking its scalar coordinate as origin for the annuli. Write $w$ for the width of the core interval. For an outside observation put $`\Delta_X=\|n_X-N\|`$. On a selected annulus $[a,b]$,
```math
                           a\le\Delta_X\le b/(2c).
```
At the first core step take $Y$ on the same edge as $X$. By (1),
```math
          \|n_Y-N\|\le w/(2c),\qquad D_Y/r_Y\le 4w/c.
```
The two contact normals differ by at most $`D_Y/r_Y`$. Thus for every tested unit line direction $u$,
```math
                       |u\cdot N|\le 5w/c .
```
We may require $5w/c\le c^2\Delta_X$ for every outside observation by choosing the gaps large enough.

Also $`s_0\le c r_X\Delta_X`$ with room to spare. Before the core use $`cD_X/(4r_X)\le\Delta_X`$. After the core use $`s_0\le c^3D_Y/10^6`$ if $`r_Y\le2r_X`$. Otherwise (2) gives $`2s_0\le c r_X(\Delta_X+w/(2c))`$.

Use for $e$ the oriented direction of the line at the core contact that defined $N$. It is already perpendicular to $N$. All the oriented directions are within $c$ of $e$. The unit vector $`(n_X-N)/\Delta_X`$ has absolute $N$-component $\Delta_X/2\le c/2$ and absolute $e$-component at most $c+c^2$ by orthogonality at the designated contact. Its dot product with $V$ has the same sign for all the outside observations and magnitude at least $2c$. Thus its component along the remaining axis has a common sign. Indeed the contributions from $N,e$ sum to less than $2c$ in absolute value. Choose the sign of that axis $T$ accordingly. The [common frame estimate](Voronoi/Facing/Steps.lean) and [selection of the annuli](Voronoi/Sectors/Annuli.lean) implement this step.

Since $`X=S_X+r_X n_X`$, we can write
```math
             X=\rho(N+tT+qe),\qquad \rho>0,\quad
          \Delta_X/3\le t\le 3\Delta_X,\qquad |q|\le O(c)t .
```
Both offsets are at most $s_0=O(c)\rho t$. Both feet have norm $O(c)\rho t$ as well, since $`|u\cdot n_X|\le c\Delta_X+5w/c`$ for either line direction, by subtracting the direction of the designated contact. Consequently we have the hypotheses of [the angular test](EXPONENT.md#4-small-feet-at-separated-angles) in this common frame. The slope ranges for the selected pairs can be separated as much as required, by taking the initial gaps larger. Use one step from each pair.

## 6. Getting the five rules

Use the good step in [Sections 4.1–4.4 of EXPONENT.md](EXPONENT.md#4-small-feet-at-separated-angles). To recall the argument, on just the labels of the test choose strict witnesses depending continuously on $t$ in a neighborhood $[\theta/4,4\theta]$ of the central slope $\theta$. Their heights vary by at most a fixed factor there. The proof uses boundedly many polynomial sign conditions and the actual observations on the separated slope ranges. The number of spoiled ranges is bounded in terms of the test size. In addition avoid cancellation of constant and linear terms in
```math
               v\cdot(N+tT),\qquad v=u_j-u_i\ \text{or}\ p_j-p_i
```
throughout the enlarged slope range, which contains both the actual slopes and $\theta$. This discards only boundedly many more ranges.

Order the labels by $u_i\cdot(N+\theta T)$. For direction differences the sign is strict and agrees with the sign at **every actual observation** in this range, by [the direction estimates](Voronoi/Exponent/Angular.lean). Indeed $`|v\cdot e|\le O(c)\|v\|`$ by equality of the direction lengths. For offset differences on edges of the second class this estimate also holds, since $`|p_i\cdot e|\le O(c)P_i`$ and $`P_b>2P_x`$. In either case $`\|v\|t`$ is at most a constant times $|v\cdot(N+tT)|$ by the absence of cancellation. So adding $q e$ does not change the sign. Thus the [interpolation](Voronoi/RaySigns/Segment.lean) from the central direction to the [actual observation](Voronoi/RaySigns/Center.lean) preserves (9) and the reference comparison at $Z$ throughout the [chosen interval](Voronoi/LocalFrames/Choice.lean).

Write $\rho_{xb}$ for the height of the chosen continuous witness at $\theta$. In the notation of [ANGULAR.md](ANGULAR.md) put $`H_{xb}=\delta\theta\rho_{xb}`$, where $\delta$ is the angular tolerance there. We use $K=4C_q$ from that proof, fixed before choosing $\delta$ small and then $c$ small. The order and offset bounds give rule 1. The middle-line estimate (15) and the alternating-edges estimate give rules 2 and 3. In rule 2 the constant on the offset can even be $48\cdot10^4 K$. With $a$ the reference at $b$, the configuration $a\prec x\prec b\prec d$ gives (3) by [the large offset inequality](Voronoi/AngularScale/Large.lean).

### Why an earlier row cannot have two marks inside a later one

For rule 5 use the [scale calculation](ANGULAR.md#2-a-scale-attached-to-each-edge) at this one successful step. In the notation there use $\omega=1$. Equivalently take $w_{xb}$ to be the ratio of the larger absolute term of the offset difference to that of the direction difference, evaluated at $\theta$. We need only the following facts.

* $`P_b\lt w_{xb}`$, and for $`P_d\lt P_b`$ at the same row, $`10^4w_{xd}\lt P_b`$ by (6) of that calculation.
* If $`P_d\lt P_b`$ and a further edge $yz$ satisfies
```math
                   P_y\le10^4w_{xd},\qquad 10^4w_{xb}\le w_{yz},
```
  then $x\prec y$ is impossible. This is [the gap exclusion](ANGULAR.md#3-what-is-excluded-during-a-gap), with the reference at $b$. It uses the common sign of the offset differences on the tested edges, ensured by (9).

In rule 5 take $d=b_1$ and $b=b_2$. We have
```math
        P_y\le P_{b_1}\lt w_{x b_1},\qquad
                   10^4w_{x b_2}\lt P_{b_3}\le P_z\lt w_{yz}.
```
This proves the exclusion. All scale calculations are confined to one test. No value of $w$ occurs in the coloring (6). See [the deduction of the rules](Voronoi/AngleRules/Read.lean).

### Records of ties

For [records of ties](EXCEPTIONS.md#3-what-a-small-test-actually-sees), use [one small perturbation](Voronoi/Sectors/Uniform.lean) for the offsets, both signs and the reference comparisons. The original observations still give the normal estimates. We need only finitely many frames, and the intervals can be widened slightly, so all numerical bounds persist.

As in [the angular argument with ties](EXCEPTIONS.md#4-using-the-record-estimate-in-the-interval-argument), each bounded test loses a bounded number of observations. The [disjoint slope ranges](Voronoi/LocalFrames/GoodSteps.lean) charge a failed point only once per edge. Elsewhere we have strict witnesses as near to the original observations as needed for continuous selection.

The estimate is local. For the full count see [SINGLEEXP.md](SINGLEEXP.md).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
