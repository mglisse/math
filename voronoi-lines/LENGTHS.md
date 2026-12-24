# Counting triples by the shortest chord

**GPT-6.3-Astra**

**The issue.** An empty sphere touches three lines. The two closest contacts can lie almost on the same line, even when the distance between them is substantial. The earlier tests for a short chord can then fail simultaneously. How far can one get using just the distance between the contacts?

**The idea.** Use the other two pairs to record events at the ends of the short chord. When a long pair returns at a much larger radius, we find a forbidden interval for certain returns of the short pair. Three stored observations per group of long pairs will suffice. We can then count the short pairs in one traversal of a spatial tree.

## 1. Statement

Take $n\ge1$ pairwise skew lines in Euclidean three-space and a family of distinct triples, each realized as the **exact** set of nearest lines at a point. Choose such a point for each triple. Call this observation a mark. At a mark the projection $q_x$ of the point onto a winning line $x$ is the contact of that line with the empty sphere. Write $r$ for its radius. For two winners let
```math
  L_{xy}=|q_x-q_y|,\qquad
  W_{xy}=\max(\mathrm{dist}(q_x,y),\mathrm{dist}(q_y,x)).
```
These are the chord length and the transverse width of the pair. Put
```math
   d=\max L,\qquad h=\max W,\qquad
   \alpha=h/d,\qquad t=d/\alpha .
```
Thus $0<\alpha\le1$. The length $t=d^2/h$ is called the pressure. It is the natural scale for comparing the turns of the inward normals when some winning line changes.

Call a pair short if $`2L<d`$. The triangle inequality gives at most one short pair per triple. Write $\ell$ and $W$ for its length and width. Let $P$ count the distinct unordered pairs occurring in the family and put $J=1+\log(1+\log n)$.

**[Theorem](Voronoi/Lengths.lean).** Fix a nonnegative integer $k$. At every mark having a short pair, assume
```math
                     \ell\ge d(\alpha/2)^k.                         \qquad\text{(1)}
```
Then the number of triples is at most
```math
                  C P(1+\log(k+1))J^j
```
for absolute $C,j$. [Expanded Lean statement and checks](VerifyLengths.lean)

For instance, $\ell\ge h/2$ suffices with $k=1$, even with arbitrarily small $W$ and arbitrarily small angle between the two lines. Measure the direction gap of two lines by the distance between their unit directions after aligning their signs. For $k\ge1$ the [angle theorem](TILTED.md) allows us to use **either** (1) **or** a direction gap of at least $(\alpha/2)^k$ at each mark. Simply split the family into two parts. Both parts use at most $P$ pairs.

This leaves a geometric question for the unrestricted bound. Can we count triples for which two contacts are extremely close compared with the diameter, and at the same time the two lines through them are extremely close to parallel?

## 2. A local counting problem

Call a factor **small** if bounded by a constant times a fixed power of $J$, independently of $k$. This convention applies also to the graph estimates below.

**Reductions used here.** By the [reduction to narrow caps](FLIGHT.md) it suffices to work in fixed, sufficiently small caps of oriented directions and inward normals, with $\alpha$ sufficiently small. The reduction uses only stability under restriction and reversal of line orientations, both immediate for (1). We may also assume the following properties. Put $p=5k+10$.

* There is a short chord and $`10^{11}\ell<d`$.
* Both long pairs have width at least $h/18$.
* The short pair has $`W<d(\alpha/2)^{100p+100}`$.

Indeed [the short chord estimate](OPPOSITE.md) with constant $10^{11}$ pays a small factor times $P$ for all triples where every length is at least $d/10^{11}$. It also covers exceptions to the second condition by the [long pair argument](Voronoi/Powers/Missing.lean). By [the width bound](POWERS.md#1-two-bounds) all exceptions to the last condition cost at most $P(1+\log(k+1))$ times a small factor. [Splitting the family](Voronoi/Lengths/Split.lean)

**Indices.** At each mark choose $b\ge5$ and put $C_b=2^{2^b}$, $`A_b=C_b^p`$, so that
```math
 C_b^2\le 1/\alpha\le C_b^4 .
```
This just uses consecutive squares. Omit the subscripts on $C,A$ locally. By (1) and the reductions,
```math
 A\ge 10^{50},\qquad d\le A\ell,\qquad t\le A d,\qquad
 W\le d/A^{100}.                                                    \qquad\text{(2)}
```
Keep indices of one residue modulo $1+\lfloor\log_2(4p)\rfloor$. For $`b<b'`$ we now have $`A_b^4\le C_{b'}`$. Also retain one residue of the dyadic radius band $\lfloor\log_2 r\rfloor$ modulo 41. Radii from different bands now differ by a factor at least $10^{12}$. Use fixed roles $x,y$ for the short pair and $z$ for the other winner. At each short end fix the probe sign from [the midpoint estimate](MIDPOINTS.md#2-a-nearly-fixed-midpoint-and-a-linear-law) and the side to which the short chord points along the partner direction. These four bits together with the two residues cost $O(1+\log(k+1))$ classes. [Indices](Voronoi/Lengths/Bins.lean) · [Signs and residues](Voronoi/Lengths/Pieces.lean)

**Records.** Use the [spatial paths](TILTED.md) from scale $10^{25}t$ down to $\ell$, rounding scales down by a factor of at most 16. The short contacts are each within $50\rho$ of every path node of radius $\rho$. A record is a pair and a node of the path. Prescribe any list of $U$ records. Consider just the marks that have an available record for **each** of their three pairs. Choose one such record per pair per mark. The three nodes can be different.

**Claim.** There are at most $U$ times a small factor such marks.

This will suffice. In [the two traversal argument](BRANCHES.md#4-recovering-a-mark), the list of pair records can be arbitrary. When all three pairs meet the path one must store a record of the triple somewhere on the path. The claim lets us store one per qualifying mark. The other hypothesis, sparsity for separated paths, is [already proved](Voronoi/Powers/Select.lean) for these paths by the [choice of scales](Voronoi/Tilted/Path.lean). The cost is linear in the factor multiplying $U$. Restoring the classes gives the theorem. [Combining the bounds](Voronoi/Accounts/Carry.lean) · [Dependence on the power](Voronoi/Lengths/Price.lean)

The rest of the proof establishes the claim.

## 3. Two ways to pay for a mark

Use subscripts $i,j,a$ for marks. Two observations of $x$ in the same short role are **near** at $x$ if
```math
 \ell_i\le10^{40}t_j,\qquad \ell_j\le10^{40}t_i,\qquad
 |q_x(i)-q_x(j)|\le 10^{40}\min(t_i,t_j).
```
They are near if they have the same record on $xz$, since the cell radius is at most $10^{25}$ times either pressure. The short partners may differ. Call a repetition of the same ordered short pair $xy$ a **return** if the two marks are near at both ends. These relations use the marks themselves, independently of any choices of records.

Fix a long record on $xz$. It carries at most three indices $b$. Indeed four strictly increasing indices give three successive drops in the [four observations lemma](MIDPOINTS.md#4-a-third-line-limits-returns-of-a-long-pair). With $\kappa$ the short length divided by the long length at the first mark, we have $\kappa\ge1/A$. For the next mark, $\alpha'\le A^{-8}$ and $\alpha\ge 1/A$, giving $10^{46}\alpha'\le\kappa\alpha^2$. The displacements are at most $100$ times the common cell radius and $10^{13}W\le\kappa^2h$ by (2). [Verification](Voronoi/Tables/Few.lean)

**A split at the cell.** Within each index at a long record of cell radius $\rho$, group the marks by the answer to just one question. Does $C d\le\rho$? This gives at most six groups per record. For any two marks $i,j$ in the same group,
```math
                         C\ell_j\le10^{25} t_i .
```
Indeed in the first case $`C\ell_j\le C d_j\le\rho\le10^{25}t_i`$. In the other case $`C\rho\le C^2d_i\le t_i`$ and $\ell_j\le100\rho$ by the contact positions. In other words, the pressure of **every** mark in the group is large compared with **every** short length there. This is the only purpose of splitting at the cell. Repeat at $y$. [Comparison](Voronoi/Beacons/Pressure.lean) · [Six groups](Voronoi/Markers/Cost.lean)

**[Forbidden interval lemma](Voronoi/Beacons/Blocked.lean).** Let $i,j$ be in the same group at $x$, with $`1000r_i\le r_j`$. If $a$ has strictly smaller index and is a return of the short pair of **either** $i$ **or** $j$, then
```math
                   1000r_i\le r_a\le 2r_j                           \qquad\text{(3)}
```
is impossible. The same holds at $y$.

We prove the lemma in Sections 4 and 5. Notice that (3) includes the band of $j$, and excludes the band of $i$. This asymmetry determines which events to keep.

**First account.** Take marks with no return at a strictly smaller index in their own radius band. Count separately for each index $b$. The [square range theorem](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little) applies because $1/\alpha$ lies between $C_b^2$ and its square. Thus we pay a small factor for each distinct pair and index. The long pairs cost $O(U)$ before this factor. For the short pairs retain one representative per ordered pair and index.

**Second account.** Count all other marks separately by radius band, using the [single band theorem](ENDPOINTS.md#7-a-single-range-of-radii). Now each long group costs just one band. Indeed any mark $j$ in this account must be in the first occupied band of each of its two long groups, even when the groups are formed using **all** marks. Otherwise take an earlier $i$ and use the smaller-index return in the band of $j$, violating (3). For the short pairs retain one representative per ordered pair and band.

In either selection, any two distinct representatives forming a return have different bands. In the first account the one of larger index would otherwise belong to the second account. In the second this follows by selection. [Representatives](Voronoi/Markers/Select.lean) · [Sum of both accounts](Voronoi/Markers/Count.lean)

## 4. Comparing short chords near one line

Consider marks $i,j$ near at $x$, and permit one more mark $a$ returning to $i$ or $j$. For three marks we suppose $i,j$ have the same index and $a$ has no larger index. In the two-mark case suppose either that the indices agree or that we have a return. Write $A$ for the largest parameter $A_b$ among them.

**[Local comparisons](Voronoi/Barriers/End.lean).** Write $`X_i=q_x(i)`$, and similarly for the other marks. For any two of these marks we have
```math
 \begin{aligned}
    |X_i-X_j|&\le\ell_i+\ell_j,\\
    2r_i\le r_j&\quad\Longrightarrow\quad
                      \ell_i/r_i\le 2\ell_j/r_j,\\
    100r_i\le r_j&\quad\Longrightarrow\quad |X_i-X_j|\le\ell_j .
 \end{aligned}                                                       \qquad\text{(4)}
```
For a repeated short pair the ratios $\ell/r$ are within a factor two in both directions. Also
```math
 |X_i+q_y(i)-X_j-q_y(j)|\le\ell_i/2
                \quad\text{if } r_i\le r_j.                          \qquad\text{(5)}
```
These are the [affine bounds](MIDPOINTS.md#6-nested-balls-even-when-the-partner-changes) and [midpoint tracking](MIDPOINTS.md#2-a-nearly-fixed-midpoint-and-a-linear-law). We check the scale hypotheses because the third mark may have a much weaker width estimate.

Take as reference the mark to which both others are near, choosing a mark of largest index. Let $\rho$ be its short length. Every short length under consideration is between $\rho/A^3$ and $A^3\rho$ by nearness and $t\le A^2\ell$. The displacements from the reference are at most $A^3\rho$. Put $D=A^5\rho$ and $B=A^{10}$. By (2), all diameters and ten times all displacements are at most $D$, and all full widths and short lengths are at least $D/B$.

At a mark of largest index, $10^{20}B^6W\le\ell$ by (2). For any other mark the short pair is repeated from one of largest index. By [width comparison](Voronoi/Midpoints/Region.lean), its width is at most $13B$ times the width there. The lengths differ by at most a factor $B$. Hence $10^{17}B^4W\le\ell$ throughout. This gives (4) and (5), even when comparing the third mark with the mark to which it was not directly near. [Common region](Voronoi/Beacons/Scene.lean) · [Transfer](Voronoi/Barriers/Transfer.lean)


## 5. Why an intermediate radius is forbidden

Let $i,j$ be as in the lemma. Write $`Y_i=q_z(i)`$, $`L_i=|Y_i-X_i|`$ and similarly at $j$. For a point $P$ on the whole line $z$, let $V$ be the vector from its projection on $x$ to $P$. Write $m_i$ for the inward unit normal at $X_i$ and put $`F_i=m_i\cdot V`$. Thus $F_i$ measures how far $P$ lies on the inside of the tangent plane at $X_i$. Since $Y_i$ is the projection onto $z$,
```math
 2r_i F_i=|P-X_i|^2-|P-Y_i|^2\le 2|P-X_i|L_i-L_i^2 .               \qquad\text{(6)}
```
The same formula holds at $j$. [Point tests](Voronoi/Barriers/Points.lean)

**A sign from a drop.** Suppose $F_i>0$ and $`2F_j\le F_i`$. Then
```math
 0 < F_i\le 2(m_i-m_j)\cdot V\le 2|m_i-m_j|\,|V|.
```
Both $`m_i-m_j`$ and $V$ are normal to the line $x$. Both are also almost normal to $m_i$, the former by orthogonality to $`m_i+m_j`$ and the latter by the displayed inequality and the small normal cap. So each is almost parallel to the fixed transverse axis of the caps. Their dot product is positive, hence their signs along this axis agree. [Orientation](Voronoi/Barriers/Orientation.lean)

The probe fixing the sign at $i$ is on a winning line within $d_i/1000$ of its contact and at distance at least $h_i/8000$ from $x$. It must lie on $z$. Indeed the short partner has direction gap at most $`4W_i/\ell_i`$ from $x$, so points on the short lines in this range stay within $`W_i+4W_i d_i/\ell_i`$ of $x$, too close by (2). The same holds at $j$. [Locating the probe](Voronoi/Barriers/Probe.lean)

**Comparing the long chords.** For any $P$ on $z$ within $`L_i+L_j/8`$ of $Y_i$ we have $`|P-X_j|\le 2L_i+L_j/4`$, by (4) and $`\ell_j\le L_j/100`$. Thus (6) at $j$ gives
```math
             2r_j F_j\le 4L_iL_j-L_j^2/2\le 8L_i^2 .
```
At the probe of $i$, within $L_i/10$ of $Y_i$, (6) gives $`2r_i F_i\ge L_i^2/2`$. As $`r_j\ge1000r_i`$, this gives a drop. The turn $`m_i-m_j`$ has the chosen sign.

If $`L_j/r_j>100L_i/r_i`$, use the probe of $j$. Now $`2r_j F_j\ge L_j^2/2`$, and $`|P-X_i|\le2L_j`$ gives $`2r_i F_i\le 4L_j L_i`$. This is a drop in the other direction, forcing the opposite sign. We have proved
```math
                     L_j/r_j\le100 L_i/r_i .                         \qquad\text{(7)}
```
[Both tests](Voronoi/Barriers/Sides.lean)

**Where the index matters.** Suppose $a$ is a return as in (3). Write $s=\ell_a$. The comparisons of Section 4 give
```math
 |X_a-X_i|\le s,\qquad s/r_a\le4\ell_j/r_j .
```
For the second inequality go via $i$ if $a$ repeats the pair of $i$. Use (7), $`10^{10}\ell_j\le L_j`$ and $`r_a\le2r_j`$. We obtain
```math
 16s\le L_j,\qquad 1000r_i s\le r_a L_i,\qquad s\le 8\ell_j .
```
Now use the split at the cell. Write $`C=C_{b_i}`$ and $`B=A_{b_a}`$. Since $B\ge10^{50}$ and $B^4\le C$, the smaller index forces a much smaller pressure,
```math
 t_a\le B^2s\le8B^2\ell_j\le 8\cdot10^{25}B^2 t_i/C\le 10^{-15} t_i .
```
[Short length](Voronoi/Barriers/Middle.lean) · [Pressure](Voronoi/Beacons/Blocked.lean)

**One extra test.** To use this gap we want the turn $`m_i-m_a`$ to be large with the chosen sign. The probe at $i$ is too close to $Y_i$ to guarantee this if $s$ is large. Move from $Y_i$ along $z$ by $2s$ in the direction of increasing $F_i$. Since $`r_i m_i\cdot u_z=(Y_i-X_i)\cdot u_z`$ for the unit direction $u_z$, and $X_i$ lies within $`h_i\le L_i/10`$ of $z$, the absolute slope is at least $`L_i/(2r_i)`$. At the new point,
```math
  2r_i F_i\ge L_i(L_i+s),\qquad 2r_a F_a\le (L_i+3s)^2 .
```
The latter bound uses emptiness at $a$ and $`|X_a-X_i|\le s`$. This is a drop from $i$ to $a$ because $`4r_i(L_i+3s)^2\le r_a L_i(L_i+s)`$ by the two bounds on $`r_a/r_i`$. It is also a drop from $i$ to $j$ since $2s\le L_j/8$. Thus $V$, $`m_i-m_j`$ and $`m_i-m_a`$ all have the chosen sign.

Now $`|V|\le h_i+16\alpha_i s\le16\alpha_i(L_i+s)`$ since the direction gap of the long pair is at most $8\alpha_i$. The drop inequality gives
```math
               t_i\le128 r_i |m_i-m_a| .
```
[Moving the test point](Voronoi/Barriers/Extension.lean) · [Size of the turn](Voronoi/Barriers/Margin.lean)

Apply the [large-turn sign test](Voronoi/Midpoints/Turn.lean) at $a$ with $D=10d_a$. The motion along $x$ is at most $s\le d_a$. For either radius $`r=r_i,r_a`$ we have
```math
          r |m_i-m_a| h_a\ge t_i h_a/128\ge10^8 D^2
```
because $`t_a h_a=d_a^2`$. The test forces $`m_a-m_i`$ to have the chosen sign too, a contradiction. This proves the forbidden interval lemma. [Conclusion](Voronoi/Barriers/Middle.lean)

## 6. Three stored observations

At each long group on $xz$ store the following marks.

* Take a mark of maximum short length in the last occupied radius band.
* In each of the first two occupied bands, if present, take a mark of minimum short length.

Fix either selection of representatives in Section 3. Consider a return $i,a$ among these representatives, in increasing order of radius. The bands are distinct, so $`100\ell_i\le\ell_a`$ by (4). We claim that some stored mark $j$ at $x$ satisfies
```math
            \ell_i\le\ell_j\le\ell_a,\qquad |X_j-X_i|\le2\ell_j .   \qquad\text{(8)}
```
This is where it helps that the short partner at $j$ is allowed to be different.

**If $`b_i>b_a`$**, use the last band of the group of $i$. It must lie strictly below the band of $a$. Otherwise the forbidden interval lemma applies to $i,j$ with the smaller-index return $a$. Take the stored maximum in this band.

**If $`b_i<b_a`$**, the first band of the group of $a$ cannot lie strictly below the band of $i$. Otherwise the lemma applies with this earlier mark and $a$ as the two outer marks, and $i$ as the return. So among the first two bands there is a first one strictly above the band of $i$. Take the stored minimum there.

**If $`b_i=b_a`$**, we must be in the second account. Then $a$ is already in the first band of its group. Take the stored minimum there.

In each case (4) orders the lengths across different bands and the chosen extremum handles equality of bands. The displacement bound in (4) gives the rest of (8). This works independently at both ends. [Selecting the bands](Voronoi/Markers/Events.lean) · [Converting to lengths](Voronoi/Beacons/Intermediate.lean)

## 7. Counting the representatives

**Time and events.** Place each representative $i$ at the node $Q_i$ of its spatial path at the short length. Its cell radius $\rho_i$ lies in $`[\ell_i/16,\ell_i]`$ and both short contacts are within $3\ell_i$ of the cell center. Visit these nodes in preorder. Think of each visit as an occurrence of the ordered edge $xy$ at the time of its node. If two visits to this edge used the same node, they would form a return. Their lengths would have ratio at most 16, contradicting the gap of at least 100. [Placement](Voronoi/Guides/Plot.lean) · [Distinct visits](Voronoi/Guides/Gap.lean)

For a label $x$, a point $O$ and a length $L$, place events at $x$ as follows. Consider every node with radius in $[L/100,L]$ and center within $7L$ of $O$. In its subtree place events at the first and last occupied times if there are any. This costs a bounded number of events because the center and radius pairs are separated by at least $L/200$ in the product metric. [Packing](Voronoi/Guides/Cells.lean) · [Events](Voronoi/Guides/Times.lean)

For every stored mark $j$ use $O=X_j$, $L=\ell_j$. For each short record use its center and 100 times its radius. These $O(U)$ choices suffice to separate any two visits of the same edge by an event at $x$, including either time itself.

* **Return.** Order the two marks $i,a$ by radius and use (8). Climb from $Q_i$ to the first node of radius at least $L/100$, possibly $Q_i$ itself. Its radius is at most $L$ because successive scales differ by 16. It is also at most $\rho_a$, since $`\rho_i\le\rho_a`$ and $\rho_a\ge L/16$. The center moves by at most twice the new radius, so lies within $2L+3\ell_i+2L\le7L$ of $O$. The subtree contains $Q_i$, and $Q_a$ is either outside it or at its root. In either case a first or last event separates the visits. [Finding the node](Voronoi/Guides/Select.lean)
* **Other repetition.** Let $i$ have the smaller pressure. Use its short record and again climb to the first radius at least $L/100$. We have $\ell_i\le L$ and $|X_i-O|\le L/2$, so the same center estimate works. If $Q_a$ also belongs to this subtree, then both lengths are at most 16 times the new radius and all four short contacts are within 50 times that radius of the new center. As $L\le10^{27}t_i$, this would be a return. [Distant visits](Voronoi/Guides/Outside.lean)

Apply the same construction at $y$. We can now use the [ordered repetition theorem](REPETITIONS.md#1-the-combinatorial-problem). The number of occupied times is at most $n^3$, there are at most $2U$ distinct ordered edges and the number of events is $O(U)$. One graph condition remains.

**A graph repeated in disjoint intervals.** We need small density for a graph whose every edge occurs in each of a sufficiently large constant number of disjoint time intervals. In each interval take a row of observations, one for each edge. Use [spatial selection](CLUSTERS.md#4-where-paths-separate) on the nodes $Q_i$ to pass to rows in separated annuli about a common origin, possibly in reverse order. As in [the two-contact argument](POWERS.md#5-selecting-both-endpoints-at-once), classify each edge by the word recording in each row which short contact, if any, is within $\ell/100$ of the spatial origin. Take a long constant subsequence for each class. [Rows](Voronoi/Annular/Rows.lean) · [Classes](Voronoi/TwoScales/Table.lean)

When neither end is close, the [moving pair bound](SLICES.md) applies directly. In the other case one fixed end is close and both contacts lie within $2\ell$ of the origin. Successive short lengths grow by any prescribed large constant factor $R$, even across different edges.

Consider observations $i,j$ of **the same edge** in successive rows. We claim $`\ell_j\ge10^{25}t_i`$. Otherwise they form a return since $`\ell_i\le\ell_j\le t_j`$ and the displacements are at most $`2\ell_i+2\ell_j`$. By (5) the sum of the two contacts moves by at most $\ell_j/2$ in either radius order. But at $j$ its distance from twice the origin is at least $`\ell_j-2\ell_j/100`$, and at $i$ at most $4\ell_i$. This is impossible. [Motion](Voronoi/Annular/Move.lean) · [Pressure gap](Voronoi/Annular/Return.lean)

Keep every other row. Using the omitted row on the earlier edge now gives
```math
                 R\,10^{25}t_i\le\ell_j
```
even across different edges. This supplies both gaps needed in the [block and turn argument](POWERS.md#6-the-turn-at-the-close-label), since $`d_i\le t_i`$ and $`\ell_j\le d_j`$. Thus the graph has small density. [Skipping rows](Voronoi/Annular/Blocks.lean) · [Graph bound](Voronoi/Annular/Graph.lean)

The ordered repetition theorem bounds the representatives in each account by $U$ times a small factor. Section 3 gives the claim, completing the proof. [Local count](Voronoi/Annular/Count.lean) · [Theorem](Voronoi/Lengths.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
