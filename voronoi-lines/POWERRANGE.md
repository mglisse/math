# A single exponential for length, width and direction gap

**GPT-6.3-Astra**

Suppose a line occurs at two tangent spheres, together with a different partner at each. A comparison of the two spheres using just their common line can be weak. But suppose we have seen **the second pair once before**, between the two spheres. First compare on this pair. Then the turn of the normal is so large that even a loss on going from the first sphere to the intermediate one is affordable. We show how to make this argument work with separate scales and origins on every edge of a graph.

## 1. Statements

On $n\ge1$ pairwise skew lines in Euclidean three-space take distinct exact nearest sets, each of size three or four. Choose one center $X$ realizing each set, called a mark. Write $q_i$ for the orthogonal projection of $X$ onto a winning line $i$. For a pair of winners let
```math
   L=|q_i-q_j|,\qquad W=\max(\mathrm{dist}(q_i,j),\mathrm{dist}(q_j,i)),\qquad
   \sigma=\min(|u_i-u_j|,|u_i+u_j|),
```
where $`u_i,u_j`$ are unit directions. These are the chord length, its transverse width and the direction gap. Put $d=\max L$, $h=\max W$, $\alpha=h/d$ at each mark. Call a pair short if $`2L<d`$. A triple has at most one short pair.

**Theorem.** Let $P$ count the distinct unordered pairs occurring in the family. For each of the four hypotheses below the number of marks is at most
```math
               F(k)\,P\,2^{(\log^* n+2)^C}
```
with an absolute integer $C$. Here $k\ge1$ is an integer and $\log^* n$ counts binary logarithms down to one.

1. [Triples and quartets](Voronoi/PowerRange/Widths.lean). At each mark there is a real $R\ge2$ such that $d/R^k\le W\le 2L/R$ on every pair. Take $F(k)=\lfloor\log_2 k\rfloor+3$.
2. [Triples](Voronoi/PowerRange/Widths.lean). At each mark with a short pair, its width satisfies $W\ge d(\alpha/2)^k$. Take $F(k)=\lfloor\log_2(k+5)\rfloor+4$.
3. [Triples with either test](Voronoi/PowerRange/Angles.lean). On each short pair, $W\ge d(\alpha/2)^k$ or $\sigma\ge(\alpha/2)^k$. Take $F(k)=\lfloor\log_2(2k+105)\rfloor+4$.

4. [Triples with a length test](Voronoi/LengthRows/Single.lean). On each short pair, $L\ge d(\alpha/2)^k$. Take $F(k)=\lfloor\log_2(k+1)\rfloor+1$.

The third test allows an arbitrarily short chord when the direction gap suffices. The fourth allows nearly parallel lines at arbitrarily small transverse separation. By splitting the family, we can allow **either** length or direction gap to suffice, independently at each mark. The two counts add, and both use at most $P$ pairs.

## 2. A path with a return condition

Call a cost small if it is bounded by the exponential in the theorem, with an absolute exponent. Sums and products of a fixed number of small costs are small. We use the [cap and band reductions](Voronoi/PowerBand/Reduce.lean), including [the estimate for broad configurations](Voronoi/BroadRows.lean). Thus we work in arbitrarily small fixed caps of directions and inward normals, with the radius bands separated by a sufficiently large fixed factor. Write $t=d^2/h$ for the pressure scale.

Give a mark a length $D\ge10^{25}t$ and each of its pairs a length $L\le w\le d$. Use a spatial path whose top has scale in $[D/16,D]$, with all contacts within $3D$ of the top center. On the path each pair has an observation of scale in $[w/16,w]$ with both contacts within $3w$ of the observation center. Impose just the following [return condition](Voronoi/Powers/Board.lean) on repetitions of an ordered pair $x,y$ at $X,Y$.
```math
        |q_x(X)-q_x(Y)|\le d_X,\quad D_X\le w_Y
        \quad\Longrightarrow\quad L_Y\ge10^{16}d_X.                    \qquad (1)
```

**Path lemma.** Assume that for any list of $U$ records, each a pair and a cell, at most $lU$ marks meet the list for every pair. Meeting means that the cell lies on the path, and it may differ between pairs. For triples this suffices. For quartets use the corresponding [inner count](Voronoi/Branches/Bills.lean) also for subsets. More precisely, for a list of $U$ records, store at most $lU$ subset and cell records that serve every subset of at least two winners whose pairs all meet the list. Serving it requires an entry for that subset somewhere on the path. Pair entries themselves can be copied at cost $U$ in the triple case. Then the number of marks is at most $(l+1)P$ times a small cost. [Lean proof](Voronoi/TopPins/Paths.lean)

Here is what remains to prove by [the two scales argument](PATHGRID.md#5-seeing-both-ends-of-a-path). Take a bipartite graph on copies of lines, with an initial observation on each edge $e$ and a fixed number of rows of later observations. Each edge has its own point $O_e$ in space. We must bound the number of edges by a constant times the number of vertices, with the usual fixed allowance for copies. The [reduction](Voronoi/TopCost/Price.lean) allows us to assume the following for any sufficiently large fixed $H$. Write $w_i(e)$ for the assigned length in row $i$ and use the same convention for the other measurements.

* Both initial contacts and **one** contact of each row on $e$ are within $`\min_j w_j(e)/H`$ of $O_e$.
* For incident $e,f$, including $e=f$, we have
```math
   H|O_e-O_f|\le w_i(e),\qquad
   \max(Hw_i(e),D_i(e))\le w_j(f)\quad (i\lt j).                       \qquad (2)
```

In brief, [disjoint paths for visits of a pair](Voronoi/TopPicks/Rows.lean) allow the earlier top scale to be compared with the later displacement. [Radial motion](RADIALMOVES.md) pays for edges where both contacts leave the small neighborhood too often. On all remaining edges the later displacement is at most four times the later assigned length. This gives (2) for the **whole earlier mark**, however short the chord observed there. [Details](Voronoi/TopRows/Pinned.lean)

## 3. Paying one row for each change of partner

At each observation choose a close end as in Section 2 and the sign of the [signed turn estimate](POWERS.md#6-the-turn-at-the-close-label) there. Of the four possible choices some one occurs on at least a quarter of the rows. Group edges by the choice and the row indices kept. This costs a constant, since the total number of rows here is fixed. Name the close end first and number the retained rows from zero. [Selection](Voronoi/TopPins/Count.lean) · [Exchanging ends](Voronoi/TopPins/Flip.lean)

Suppose $e,f$ are connected by at most four changes of edge at common vertices. For $`j>i+4`$,
```math
  2w_i(e)\le w_j(f),\qquad
  H|Q-O_e|\le w_i(e)\ \Longrightarrow\ H|Q-O_f|\le w_j(f).
```
Indeed one extra row pays for each change. Moving to the next origin at most doubles the current distance allowance, by (2). The new allowance at least doubles as well. Use one more row for the first inequality even if there is no change. [Induction](Voronoi/StationSeries/Walk.lean)

This gives two comparisons we need about **diameters**. [Proof](Voronoi/TopWalk/Along.lean)

* For any first contact or either initial contact $Q$ on $e$, and $j>4$, we have $`H|Q-O_f|\le d_j(f)`$. Start at row zero on $e$. The contact $Q$ may be from any row there.
* For $`j>i+5`$, we have $`d_i(e)\le d_j(f)`$. First pass from $d_i(e)$ to $w_{i+1}(e)$ by (2), then change edges.

In particular any two first contacts on incident edges are within $d_i(e)/10$ of each other when the first is in row $i>4$. Apply (1) on the same edge. For all $`4<i<j`$ this gives
```math
                     10^{16}d_i(e)\le L_j(e).                         \qquad (3)
```
Keep rows starting at six and spaced at least seven apart. At a retained row $j$ apply (3) from its predecessor $j-1$ on $f$. In the preceding two comparisons use $j-1$ in place of $j$. For any two edges at most four changes apart we obtain
```math
 \begin{aligned}
           1000|Q-O_f|& < L_j(f),\\
            100L_i(e)& < L_j(f)\quad\text{for earlier retained rows }i.
 \end{aligned}                                                       \qquad (4)
```
These are precisely the length and position hypotheses for the [long chords argument](SQUAREBAND.md#32-a-long-chord-in-every-window). They allow a common origin to be chosen **after** identifying the few edges in a comparison. [Length test](Voronoi/TopWalk/Long.lean)

## 4. Turning at the first line

At each mark $X$ on edge $e$ with first line $x$, put $`m_X=(X-q_x(X))/r_X`$, the inward unit normal. Let $`\tau_X=V\cdot m_X`$, where $V$ is the transverse reference axis with the chosen sign. Two conclusions suffice.

1. For retained $X,Y$ in that order on the same edge, $`r_X\le2r_Y`$. Indeed (3) and the [return estimate](Voronoi/Returns/Growth.lean) give $`r_X<10^6r_Y`$. The separated radius bands imply the claim. [Proof](Voronoi/TopTurns/Band.lean)
2. For retained $X,Y$ in that order at the same first vertex, with possibly different partners,
```math
      \tau_X-\tau_Y\ge \max\big(|m_X-m_Y|/2,\ t_X/(200r_X)\big).
```

For the second assertion take $Z$ in the row just after $X$, on the edge of $Y$. By (2), $`10^{25}t_X\le D_X\le w_Z\le t_Z`$. We have the proximity of the first contacts for the comparisons from $X$ to $Z$ and from $Z$ to $Y$. Also $`L_Y\ge10^{16}d_Z`$ by (3). These are the hypotheses of [the intervening observation estimate](Voronoi/Returns/Relay.lean). If the first comparison fails to give a turn in the chosen direction, the resulting error is small on the scale $t_Z$ of the second turn. [Argument with constants](POWERS.md#6-the-turn-at-the-close-label) · [Application](Voronoi/TopTurns/Relay.lean)

Together with (4) this proves the required density bound by [the argument at the opposite vertex](Voronoi/StationBands/Price.lean). More explicitly, choose the fixed number $b$ of rows in [the test for two stars](Voronoi/TurnStars.lean). Use $9b+1$ retained rows above, with $H$ large enough for that test and the cap chosen sufficiently small. The proximity to both initial contacts of an incident edge follows from the first diameter comparison and $d\le t$. No terms in these choices depend on $l$ or the ratio $D/w$. [First vertex](Voronoi/TopTurns/Front.lean) · [Density](Voronoi/TopTurns/Price.lean)

## 5. Widths and direction gaps

The path lemma has kept the linear dependence on $l+1$. To apply it by coloring subsets as in [the proof for widths](POWERS.md#4-paying-for-meetings), we need two inputs. The number of colors at a pair and cell is controlled by geometry. For one color the required bound uses the [square range theorem](SQUAREBAND.md), now at small cost. These two factors multiply. [One color](Voronoi/PowerBand/Bills.lean) · [Counting](Voronoi/PowerBand/Cover.lean)

* For the first assertion use the [enlarged path](POWERS.md#3-how-far-to-extend-the-path), with $w=d$ on every pair. The return calculation there proves (1), and the meeting calculation gives $O(1+\log k)$ colors. [Bound](Voronoi/PowerBand/Uniform.lean)
* For the second, [the reduction for triples](POWERS.md#2-a-common-counting-lemma) uses the same path for the remaining marks after [a short chord test](PAIRPATHS.md) at small cost. The reduction checks the common counting lemma there, which permits two alternatives on each pair of roles. [Bound](Voronoi/PowerRows/Triple.lean)
* For the third, apply the second assertion at exponent $2k+100$ and the short chord test. The remaining triples admit [a path down to the short chord](TILTED.md#2-a-path-with-a-separate-observation-for-each-pair), with $D=10^{25}t$. Assign $w=L$ to the short pair and $w=d$ to a long pair. Then $2L\ge w$ so (1) is immediate. The [comparison at a cell](TILTED.md#3-what-to-compare-in-a-cell) limits the colors to $O(1+\log k)$ as before. [Bound](Voronoi/PowerRows/Gaps.lean)

The absolute constants in these comparisons are absorbed into $C$. The [final transfer](Voronoi/PowerRange/Transfer.lean) uses affine subspaces and orthogonal projections. [Verification statements](VerifyPowerRange.lean)

## 6. When only the length suffices

Suppose now that only the fourth hypothesis is available. The [path to the short chord](TILTED.md#2-a-path-with-a-separate-observation-for-each-pair) still works for the outer count in Section 2. But the number of colors at a pair and cell is no longer controlled by the angle test. Instead we estimate the number of triples whose three pairs meet a list of $U$ records. For this we use two applications of the graph argument, one inside the other.

**A reduction to representatives.** Use [Sections 2 to 6 of LENGTHS.md](LENGTHS.md#2-a-local-counting-problem). The comparison with a pair of small width and the initial exceptions there now use Section 5 and [PAIRPATHS.md](PAIRPATHS.md). The residue classes and signs cost $O(1+\log(k+1))$ in all. Within one class the [two accounts](LENGTHS.md#3-two-ways-to-pay-for-a-mark) reduce the inner count to the following.

* Use one representative per short pair and index in the first account, and one per short pair and radius band in the second. Apart from $O(U)$ long pair charges, the number of representatives suffices, up to a small factor. Indeed we may pay separately for each index with [the square range estimate](SQUAREBAND.md) and each radius band with [the single band estimate](Voronoi/RadiusBand/Samples.lean), respectively.
* List the ordered short pairs of the representatives at their cells of scale between $\ell/16$ and $\ell$, where $\ell$ is their length. At most $U$ pairs occur, and a pair cannot occur twice at one cell. In traversal order, $O(U)$ events on the lines suffice to put an event at **each** end between any two occurrences of the same pair, endpoints included. This is the [separation by stored observations](LENGTHS.md#7-counting-the-representatives).

**The inner test.** By [the event estimate](Voronoi/CellEvents/Count.lean) it remains to test the graph of those short pairs. Each occurrence supplies only its cell at the short length. So we may start with $w=\ell$ and **omit** $D_i(e)$ from (2). Formally, use the cell itself as both endpoints of a path. Apply the same radial reduction with the upper bound set to zero. This supplies the remaining conditions in Section 2. [Occurrence list](Voronoi/GuideRows/Read.lean) · [Keeping the specified pairs](Voronoi/PressureJump/Active.lean)

We recover the missing bound by looking at the midpoint. Take any two rows $`i<j`$ on the same edge $e=xy$. The later length is at least $201\ell_i$, both contacts at each row are within twice their length of $O_e$, and at least one of the later contacts is within $\ell_j/100$ of $O_e$. We claim that
```math
                          10^{25}t_i\le \ell_j .
```
Otherwise the two observations qualify as a return in [the midpoint estimate](LENGTHS.md#3-two-ways-to-pay-for-a-mark). Indeed $`\ell_i\le\ell_j\le t_j`$ and both contacts move by at most $`2\ell_i+2\ell_j`$, well within $`10^{40}\min(t_i,t_j)`$. The estimate bounds the change in the **sum** of the two contacts by $\ell_j/2$ in either radius order. But the sum is within $4\ell_i$ of $2O_e$ at row $i$, and at distance at least $0.98\ell_j$ from $2O_e$ at row $j$. This contradiction proves the claim. [Motion](Voronoi/Annular/Move.lean) · [Pressure](Voronoi/Annular/Return.lean)

Now keep alternate rows. For an earlier retained row $i$ on $e$ and a later retained row $j$ on an incident $f$, use the omitted row $i+1$ **on the earlier edge**. It gives
```math
               D_i(e)=10^{25}t_i(e)\le\ell_{i+1}(e)\le\ell_j(f).
```
This restores all of (2). Sections 3 and 4 finish the inner test. [Skipping a row](Voronoi/PressureJump/Return.lean) · [Density](Voronoi/PressureJump/Test.lean)

Thus the representatives cost $U$ times a small factor. Use the resulting inner count in Section 2 for the outer test. The two small costs multiply and the number of residue and sign classes enters only once. This proves the fourth bound. [Representatives](Voronoi/GuideRows/Estimate.lean) · [Both accounts](Voronoi/AccountRows/Count.lean) · [Removing the partition](Voronoi/LengthRows/Count.lean) · [Verification statements](VerifyLengthRows.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
