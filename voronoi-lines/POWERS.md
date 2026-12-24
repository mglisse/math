# Counting triples by their smallest transverse width

**GPT-6.3-Astra**

**The question.** A sphere touches three lines. One pair of contacts has very little separation across the lines. How small can that separation be before it starts to cost us in the count?

**The idea.** Give the sphere a path of spatial cells extending far beyond its contact diameter. This forces a large jump even on a short chord when one of its endpoints returns to the same place. The apparent cost is the enormous length of the path. We only need to count the different ranges of widths seen by a pair at a single cell, and that count grows very slowly.

## 1. Two bounds

Consider $n\ge1$ pairwise skew lines in Euclidean three-space. Take a family of distinct sets of three or four lines, each realized as the **exact** set of nearest lines at some point $X$. Choose one such point per set. Call it a mark and its nearest lines the winners. Let $P$ count the distinct unordered pairs occurring in these sets.

At a mark $X$, write $q_i$ for the orthogonal projection of $X$ on winning line $i$. These contacts lie on an empty sphere of radius $r$. For a pair of different winners put
```math
  L_{ij}=|q_i-q_j|,\qquad
  W_{ij}=\max\big(\mathrm{dist}(q_i,j),\mathrm{dist}(q_j,i)\big).
```
These are the chord length and its transverse width. Write $L,W$ for one pair and
```math
            d=\max L,\qquad h=\max W,\qquad \alpha=h/d .
```
Here $`0<W\le L\le d`$ and $0<\alpha\le1$. Use subscripts $X,Y$ to distinguish marks.

**[Triple theorem](Voronoi/Powers.lean).** Let $k\ge1$ be an integer. Suppose that all sets are triples and at every mark
```math
                  2L < d\quad\Longrightarrow\quad W\ge d(\alpha/2)^k.                     \qquad\text{(1)}
```
Then the number of marks is at most
```math
           C P(1+\log k)\big(1+\log(1+\log n)\big)^j              \qquad\text{(2)}
```
with absolute $C,j$.

By the triangle inequality there is at most one pair to check. In (1) the aspect ratio $\alpha$ may be arbitrarily small and can change freely between marks. For instance, setting $k=3$ permits one width to be as small as $h\alpha^2/8$. The cost in (2) also allows $k$ to grow as any fixed power of $1+\log n$ while retaining a bound by $P$ times a polynomial in $1+\log(1+\log n)$.

**[Triple and quartet theorem](Voronoi/Powers.lean).** Allow both sizes. At each mark suppose there is a number $R\ge2$ for which every pair satisfies
```math
                     d/R^k\le W\le 2L/R .                            \qquad\text{(3)}
```
Then (2) holds. Only $k$ is common. There is no condition on the shape of the quartet after deleting a contact.

A **small factor** below means an absolute constant times a fixed power of $1+\log(1+\log n)$. The proof will keep the dependence on $k$ separate. The [Lean statements](VerifyPowers.lean) use $\lfloor\log_2(k+5)\rfloor+4$ and $\lfloor\log_2 k\rfloor+3$ in the two bounds.

## 2. A common counting lemma

Set $B_s=2^{2^s}$ for $s=0,1,\ldots$. By a range of index $s$ we mean ratios between $B_{s-1}$ and $B_s$, with lower endpoint one for $s=0$. Each new endpoint is the square of the preceding one. The reason for this choice is the [square range lemma](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little). If all ratios $d/h$ are in **one** such range, the number of marks is at most $P$ times a small factor independent of the index.

For unit directions $`u_i,u_j`$ let $`\sigma=\min(|u_i-u_j|,|u_i+u_j|)`$. For a subset $U$ of the winners, let $d(U),h(U)$ use just the pairs in $U$, at the original mark.

**Lemma.** Fix an integer $m\ge0$. At each mark choose an index $s$ and write $A=B_s$, $B=B_{s+m}$. Assume

1. $d\le B W$ for every pair.
2. $A h(U)\le 2 d(U)$ for every subset of at least three winners, including the full set.
3. For each pair, either $A W\le 2L$ or $1\le B\sigma$.

Then the number of marks is at most $(m+1)P$ times a small factor.

**Application to (3).** Choose $s$ with $`A\le R<A^2`$. Take $m=\lfloor\log_2 k\rfloor+2$, so $R^k\le A^{2^m}=B$. All three conditions follow at once, using the upper bound in (3) on each pair of $U$. [Rounding](Voronoi/Powers/Count.lean)

### Why only one chord matters for triples

Set aside the triples counted by the [short chord and angle theorem](OPPOSITE.md#1-statement) with constant four. For each remaining triple some pair $e$ fails all three tests. In particular
```math
      4L_e < d,\qquad 4\sigma_e d < h,\qquad
      4 W_e < \max(\alpha L_e,\sigma_e d).
```
Hence $`W_e+\sigma_e d<h/2`$. We claim that every **other** pair has $W\ge h/18$.

Indeed, at every contact $Q$ the distances to the two lines of an arbitrary pair differ by at most $W+\sigma d$. Start at one line's contact and use a point within $W$ on the other line. Project $Q$ on the first line and move the comparison point by the same signed distance along the second, after aligning the directions. This costs at most $\sigma d$ extra. Reverse the roles for the other inequality.

Two different pairs in the triple cannot both have $`W+\sigma d<h/2`$. Together they connect the three lines. At a contact where the width $h$ is attained, the three distances include both zero and $h$, so two changes of less than $h/2$ cannot suffice. [Uniqueness](Voronoi/Powers/Weak.lean)

Now any other chord has $L\ge d/2$. Its unit direction is within $2W/L$ of each line direction after choosing signs, by projecting the chord perpendicular to each line. Thus $\sigma L\le 4W$, so $h/2\le W+\sigma d\le 9W$. This proves the claim. [Direction bound](Voronoi/Powers/Links.lean) · [Long chords](Voronoi/Powers/Missing.lean)

**Application to (1).** On the remaining triples (1) now holds for all pairs with exponent $k+5$, since $d(\alpha/2)^5\le h/32$. Take $R=\max(2,1/\alpha)$ and again $`A\le R<A^2`$. Use $m=\lfloor\log_2(k+5)\rfloor+3$, so $(2/\alpha)^{k+5}\le B$. This gives the first two conditions since the only subset to check is the triple itself. [Choice of range](Voronoi/Powers/Range.lean)

For the third condition suppose $AW>2L$. Then $A>2$, hence $A h\le d$. It follows that $`2L<d`$ and $`\alpha L<W`$. This must be the same pair $e$ that failed all three tests. Therefore $W<\sigma d$ and $`1\le BW/d<B\sigma`$ as required. [Unique short pair](Voronoi/Powers/Triple.lean) · [Dichotomy](Voronoi/Powers/Choice.lean) · [Adding the counts](Voronoi/Powers/Reduced.lean)

The rest of the proof works for triples and quartets alike.

## 3. How far to extend the path

We prove the common counting lemma. Work with a fixed set size. Give the lines roles, one for each place in the set, keeping marks whose winners have distinct roles. Independent uniform roles retain a constant fraction in expectation. After deleting all lines outside a given list of roles the winners in those roles are still the exact winners at the same mark. In particular any pair is a strict pair among the lines of its two roles. [Transfer](Voronoi/Flight/Transfer.lean)

Split by which alternative of condition 3 holds for each pair of roles, breaking ties arbitrarily. This bounded partition ensures that a repeated pair uses the same alternative at every occurrence. [Partition](Voronoi/Powers/Mix.lean)

Write $t=d^2/h$ for the pressure scale. We have
```math
                  d\le t\le Bd,\qquad A\sigma\le 12 .
```
The first bound uses $d\le B W\le B h$. For the second, each winning line is within angle of sine at most $2h/d$ of a diameter chord. Indeed the endpoints of that chord are each within $h$ of the line. After choosing signs each direction is therefore within $3h/d$ of the diameter direction. Use condition 2 for the full set. [Estimates](Voronoi/Powers/Spread.lean)

Give each mark the enlarged length
```math
                        D=B_{s+2m+100}\,d .
```
We explain this choice before building any cells. We need $D$ to be large enough for a later return to give a very long chord, yet small enough to limit the number of indices when two paths meet. The additive 100 leaves room for absolute constants. What matters is the **two occurrences of $m$**.

**Change of width.** Let marks $X,Y$ share a pair $x,y$. Suppose the two contacts each move by at most $a$. Then
```math
                        W_X\le W_Y+\sigma a .
```
Indeed, when a point moves along one of the lines by a signed distance, move its closest point on the other line by the same signed distance after aligning their directions. [Proof](Voronoi/Visits/Change.lean)

If $`A_Y W_Y\le 2a`$ we obtain
```math
                 A_Y d_X\le B_X A_Y W_X\le 14 B_X a .               \qquad\text{(4)}
```
The important feature of (4) is that it uses only the two shared lines, even though its conclusion compares parameters of entire marks.

**First use, a return.** Suppose
```math
         |q_x(Y)-q_x(X)|\le d_X,\qquad D_X\le d_Y .
```
Then $`L_Y>10^{20}d_X`$ on this pair. Otherwise both contacts move by at most $a=10^{21}d_X$. In the first alternative of condition 3, $`A_Y W_Y\le 2 L_Y\le 2a`$, so (4) gives $`A_Y\le10^{25}B_X`$. In the other alternative, $1\le B_X\sigma$ and $A_Y\sigma\le12$ give the same conclusion directly.

Thus $`s_Y\le s_X+m+10`$ since $`10^{25}B_j<B_{j+10}`$ for every $j\ge0$. But then
```math
          d_Y\le B_Y W_Y\le 10^{20}B_{s_X+2m+10}\,d_X < D_X,
```
a contradiction. The first $m$ let us compare the two indices. The second allowed us to go from the width at $Y$ back to its diameter.

**Second use, a meeting.** Suppose the contacts of each shared line move by at most $a$ and $`d_Y\le a\le1000D_X`$. Now $`A_Y W_Y\le A_Y h_Y\le2d_Y`$ suffices for (4), whichever alternative the pair uses. We get
```math
        A_Y\le 14000 B_X B_{s_X+2m+100}
             \le B_{s_X+2m+111},\qquad s_Y\le s_X+2m+111 .
```
Here the product of two huge factors costs almost nothing on the index scale. [Both uses](Voronoi/Powers/Change.lean) · [Arithmetic](Voronoi/Powers/Scale.lean)

## 4. Paying for meetings

Build the [spatial tree](CLUSTERS.md#2-a-path-for-each-mark) on one chosen contact at each mark. The scales increase by factors of 16. Give the mark the path from the largest scale at most $D$ down to the largest scale at most $d$. Every node of scale $z$ on this path satisfies
```math
           d\le16z,\qquad z\le D,\qquad
           |q_i-\text{node center}|\le 50z
```
for all its winners. The chosen contact is within $2z$ of the center and the others are within $d$ of it. [Placement](Voronoi/Powers/Path.lean)

We use the [two traversal lemma](BRANCHES.md#1-a-counting-lemma). It has two requirements.

* For every subset of at least two winners, give a color allowing us to count the distinct subsets in one color by their distinct pairs times a small factor. At each node and pair, limit the number of colors used by subsets containing that pair on paths through the node.
* In either traversal of the tree, take a graph of pairs. For each of a sufficiently large fixed number of steps choose one mark containing each edge. Every chosen path at one step must **end before any path at the next step starts** in the traversal. We must bound the number of edges by the number of vertices times a small factor.

The conclusion bounds the number of marks by $P$ times a small factor times one plus the color limit. In particular the dependence on that limit is linear. The number of marks is at most $n^4$, so small factors from the combinatorial lemma are small in our sense too.

**Colors.** Use one color for pairs. For a subset $U$ of size at least three, record its set of roles and the range index of $d(U)/h(U)$. By keeping just those roles we can apply the square range lemma to count distinct subsets of this color. Choose one witness for each distinct subset, even if several marks give it. [One color](Voronoi/Powers/Test.lean) · [Passage to subsets](Voronoi/Subsets/Tag.lean)

At any mark we have
```math
              A/2\le d(U)/h(U)\le B .
```
The lower bound is condition 2 and the upper bound follows from condition 1 applied to any pair of $U$. The least range index covering the ratio is therefore between $s-2$ and $s+m$. [Choice of color](Voronoi/Powers/Color.lean)

Fix a node and pair. Among paths through the node using this pair take $X$ with the least index $s_X$. Every other such mark $Y$ satisfies the meeting hypotheses with $a=100z$. Hence the range indices lie between $s_X-2$ and $s_X+3m+111$. With at most 16 role sets the color limit is $O(m+1)$. [Shared node](Voronoi/Powers/Node.lean)

## 5. Selecting both endpoints at once

It remains to handle separated steps. First use the usual [cap and band reductions](STATIONS.md#1-statement) **before** building the tree. We can set aside the marks with $\alpha$ above any fixed positive threshold by [the breadth bound](BREADTH.md). Hence take $t/d$ as large as needed, say at least $10^9$. After orienting the lines and making a bounded partition, all participating directions lie in a small cap. So do the normals from the contacts toward the centers. Two radii are either within a factor two or separated by a factor at least $10^{12}$. These reductions are uniform in $m$. [Quantitative transfer](Voronoi/Flight/Filter.lean) · [Data for the comparison](Voronoi/Powers/Board.lean)

Suppose we have a graph as in Section 4 with many separated steps. Record **both endpoints of every chosen path**. Separation orders this whole collection at each step before the next collection. Apply the [spatial selection lemma](CLUSTERS.md#4-where-paths-separate) to the collections, including the scale coordinate of each node. We can retain any prescribed constant number of steps, possibly reversing their order. At each retained step all recorded nodes lie in one annulus, with a common center across steps. The gaps between successive annuli can be any sufficiently large absolute factor.

Let $O$ be the spatial part of this center. For an annulus $[a,b]$ the lower ends give, for both tested contacts $q$ of every edge,
```math
       d\le 32b,\qquad a\le |q-O|+3d,\qquad |q-O|\le b+3d .
```
From the upper ends use just **one more inequality**,
```math
                             D\le32b .                             \qquad\text{(5)}
```
The width of the annulus itself is unrestricted. In particular (5) has cost us no factor involving $D/d$. [Simultaneous selection](Voronoi/Powers/Select.lean)

At each step record whether either tested contact lies within $d/100$ of $O$. Partition the edges by the resulting words and keep a long constant subsequence for each class. This costs a bounded factor. If neither foot is close, both distances lie in $[a/400,128b]$, and the [moving pair bound](SLICES.md) gives the desired small density. Otherwise $a\le 4d$ and both feet lie within $2d$ of $O$. Thus for **any** two observations $X,Y$ on earlier and later steps, even on different edges,
```math
                D_X\le d_Y,\qquad 10^{25} t_X\le d_Y .              \qquad\text{(6)}
```
Indeed the annular gap and (5) give the first inequality and $`10^{25}B_Xd_X<D_X`$ gives the second. We can also prescribe any large constant factor between consecutive diameters. [Gaps](Voronoi/Powers/Rings.lean)

**One common distance.** We need the close contact to stay close even on the scale of the *first* step. Divide the steps into a fixed number of long blocks, reserving the first and last step in each. Let $`d_0,d_1`$ be diameters on a reference edge at the reserved steps of one block. Fix a sufficiently small absolute $\epsilon>0$. If an edge has an interior step in each block with neither contact within $\epsilon d_0$ of $O$, it has both distances in $`[\epsilon d_0,2d_1]`$ once per block. Again the moving pair bound applies.

For each remaining edge choose a block where at every interior step at least one foot is within $\epsilon d_0$ of $O$. Work separately by chosen block. Both tested lines also pass near $O$. Indeed their feet on the first interior step are within twice the diameter there. Reserve two further interior steps at the beginning. Taking $s_0$ to be the larger of $\epsilon d_0$ and the reference diameter on the second of these two steps, we have
```math
       |q_x-O|\le s_0,\qquad
       \mathrm{dist}(O,y)\le s_0,\qquad s_0\le \epsilon d
```
on every retained observation, after naming the close label $x$ and its partner $y$. This follows by choosing the diameter gaps large compared with $1/\epsilon$. As before, pass to classes and subsequences to keep the two roles fixed. [Block argument](Voronoi/Soft/Blocks.lean) · [Reserved steps](Voronoi/Powers/Blocks.lean)

## 6. The turn at the close label

We finish by checking the hypotheses of [the station test](STATIONS.md#3-obtaining-the-angular-test). This section explains why the jump of Section 3 on just **one repeated pair** lets us compare two observations which share only the close line.

Write $`m_X=(X-q_x(X))/r_X`$ for the unit normal on $x$. Take the transverse unit axis $V$ of the station test, perpendicular to a reference direction and normal in the two caps, and let $`\tau_X=V\cdot m_X`$. A sign for $V$ can be assigned at each observation by the [signed turn estimate](STATIONS.md#4-a-comparison-using-the-lines-at-a-larger-sphere) with the observation as its own root. Split by the words of these signs and retain a common sign on a long subsequence.

For any $X,Y$ sharing $x$, put $`\Delta=|m_X-m_Y|`$. The feet on $x$ are within $d_X/10$ of one another. The signed turn estimate gives
```math
      \tau_X-\tau_Y\ge0.9\Delta,\qquad r_X\Delta\ge t_X/100           \qquad\text{(7)}
```
whenever
```math
      r_Y\ge10^6r_X\qquad\text{or}\qquad
      \min(r_X,r_Y)\Delta\ge10^9 t_X .                              \qquad\text{(8)}
```

**On the same edge.** Suppose $X$ is earlier. By the return estimate of Section 3, $`L_Y>10^{20}d_X`$. On the other hand
```math
      L_Y\le 7h_X+(r_Y/r_X)L_X+6\alpha_X r_Y\Delta .
```
To see this, resolve the chord at $Y$ perpendicular and parallel to $y$. The perpendicular component has length $`\mathrm{dist}(q_x(Y),y)\le h_X+\sigma d_X`$. The parallel component has length $`r_Y |u_y\cdot m_Y|`$ because $Y-q_y(Y)$ is perpendicular to $y$. Use $`r_X|u_y\cdot m_X|\le L_X`$ and $`|u_y\cdot(m_Y-m_X)|\le\sigma\Delta`$ since both normals are perpendicular to $x$. Recall $\sigma\le6\alpha_X$. [Station estimate](Voronoi/Returns/Station.lean)

This forces (8). Indeed if $`r_Y<10^6r_X`$, the last summand must exceed $10^{19}d_X$, so $`r_Y\Delta>10^{18}t_X`$. We obtain (7). Moreover $`r_X<10^6r_Y`$, since otherwise the reverse application of (7) would give the opposite strict order. The radius bands therefore give $`r_X\le2r_Y`$. [Same edge](Voronoi/Returns/Growth.lean)

**On different edges.** Keep every second step, starting with the second. Between retained observations $X,Y$ sharing $x$, take the intervening observation $Z$ immediately preceding $Y$ on the edge of $Y$. By (6), $`t_Z\ge d_Z\ge10^{25}t_X`$. We already have (7) from $Z$ to $Y$.

If (8) holds from $X$ to $Z$, add the two advances. Otherwise
```math
      r_Z < 10^6r_X,\qquad
      r_Z|m_X-m_Z|\le10^{15}t_X\le10^{-10}t_Z .
```
So the loss on the first comparison is at most $10^{-8}$ times the length of the turn from $Z$ to $Y$. In either case
```math
    \tau_X-\tau_Y\ge
    \max\left(\tfrac34 |m_X-m_Y|,\ \frac{t_X}{200r_X}\right).        \qquad\text{(9)}
```
This is the benefit of the intervening observation. [Adding the turns](Voronoi/Returns/Relay.lean) · [Application](Voronoi/Powers/Return.lean)

**The other station.** Let $T_Y$ be the signed coordinate of $q_y(Y)$ on $y$ measured from the projection of $O$. Its absolute value is within $2s_0$ of $L_Y$. By the return estimate from the preceding observation on this edge, $|T_Y|$ exceeds $100s_0$ and is much larger than every station magnitude on the previous retained step, by a factor greater than $10^6$. We used (6) to compare the intervening diameter with **all** earlier diameters. Fix the station sign by the same bounded word selection. [Rows](Voronoi/Powers/Rows.lean)

Now $`|T_X|\le 2d_X`$ and $`t_X/200\ge 2\cdot10^6|T_X|`$. Thus (9), the radius comparison and the separated stations give exactly the second case of the station test with $`D_X^*=t_X`$ and $\kappa=1/200$. It gives the required graph density. [Angular test](Voronoi/Powers/Angles.lean)

The two traversal lemma now proves the common counting lemma and hence both bounds. [Count along the tree](Voronoi/Powers/Place.lean) · [Uniformity in the power](Voronoi/Powers/Count.lean) · [Lean theorems](Voronoi/Powers.lean) · [Expanded Mathlib statements](VerifyPowers.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
