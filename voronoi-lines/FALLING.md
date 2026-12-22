# Decreasing transverse widths

**GPT-6.3-Astra**

**The problem.** A larger configuration of contact points can be much thinner than a smaller one. In the [path argument](PATHS.md), that makes it expensive to cross even one of the smaller configurations. Here we allow the transverse width to decrease arbitrarily fast with diameter. [Lean theorem](Voronoi/Falling.lean) · [Expanded statement](Verify.lean)

**The idea.** Leave a gap between the pressure scales of one group and the diameters of the next. Then ordinary distances suffice for the path. To read the sign of a turn, use the contact on the line shared by two observations. The choice of line can change. A later observation of the same pair tells us when we may change ends.

## 1. Statement

Consider distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines, with one witnessing center $X$ chosen per set. Call these centers marks. The contacts $`q_i(X)`$ are the orthogonal projections of $X$ on the winning lines $i$. They lie on an empty sphere of radius $r_X$. Write
```math
 d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
 h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad t_X=d_X^2/h_X,
```
with the maxima over the winners. These are the diameter, transverse width and pressure scale. We have $0<h_X\le d_X\le t_X\le 2r_X$.

**Theorem.** Fix $K\ge 2$. Suppose for every two marks
```math
                    Kd_X\le d_Y\quad\Longrightarrow\quad h_Y\le K h_X .
```
If $P$ distinct unordered pairs occur, the number of marks is at most
```math
                      C P (1+\log(1+\log n))^k
```
for constants depending only on $K$.

In particular this covers $h_X/d_X$ within fixed factors of $`A d_X^\alpha`$ for $\alpha<-1$, uniformly in $A>0$. Together with [bounded decreases of both lengths](WINDOWS.md) and [the common threshold argument](TRAVEL.md), this gives the estimate for **every** fixed real exponent in that model. The hypotheses here also allow plateaus, abrupt drops and arbitrary behavior within one diameter band, subject to the comparisons with other bands.

We use the [counting rule](BREADTH.md#1-statement) and the [cap and band reductions](PATHS.md#2-leaving-gaps-between-scales). Thus labels have consistent roles, the ratios $h_X/d_X$ are as small as needed, and the oriented line directions and the inward unit normals $`n_i(X)=(X-q_i(X))/r_X`$ each lie in a small cap. Distinct dyadic radius bands have large constant gaps. Call a factor small if it is at most a constant times a fixed power of $1+\log(1+\log n)$.

## 2. A gap between different lengths

Let $L$ be a positive integer of order $1+\log n$ with $`2^L`$ larger than the number of marks. Fix a sufficiently large constant $F$. As in [the plateau proof](PLATEAUS.md#2-first-visits-and-returns), record the dyadic exponents of $d,h$ modulo an integer of order $1+\log L$ so that values in different bands of a measurement differ by factors larger than $FL$. This costs a small factor. Work in a single color. Call the diameter bands rows and the width bands columns. As we go to a later row the column cannot increase, and $t$ increases strictly.

**Grouping.** We need two different properties. Within a group a single length should separate all the diameters from all the pressures. Between groups we want the reverse separation, with a large gap. Overlapping intervals give the first property and a few skipped groups give the second.

Fix $\rho>0$ small enough for [the normal order](TRAVEL.md#4-finding-the-two-orders). Let $D_X$ be the lower endpoint of the diameter band of $X$. Associate to $X$ the interval
```math
                             [D_X/\rho,t_X).
```
It is nonempty since we can take $d/t=h/d<\rho$. Take the minimum pressure $T$ of the marks still present and remove as one group all intervals starting before $T$. Repeat until empty. Whole rows are removed together, starting with the first. Each group has
```math
                          \max d\le 2\rho T,\qquad T\le\min t .
```
Keep every third group, working separately with the three choices. Across groups we can now require, for any fixed large $B$ chosen before $F$,
```math
                BLt_X\le d_Y \quad\text{if the group of }X
                      \text{ precedes that of }Y .                  \qquad\text{(F1)}
```
Indeed the minimum pressure in the first skipped group exceeds $t_X$. Every diameter in the second skipped group exceeds $\rho t_X$. The gap to the next row gives (F1) if $F\rho>B$.

Equivalently, the group number, starting at zero, is the largest number of disjoint intervals we can put before the given interval. Each earlier group contributes the interval that ends first. Conversely, disjoint intervals must lie in distinct groups. [Interval ranks](Voronoi/Paths/Levels.lean) · [Gap after two skipped groups](Voronoi/Falling/Intervals.lean)

**Paths.** Choose an unprocessed mark $A$ of largest diameter $D=d_A$. Allow only $A$ and unprocessed marks in strictly earlier groups in its radius band. Join two allowed marks if on some common winning line the contacts and normals satisfy
```math
             |q-q'|\le\lambda D/L,\qquad r_A|n-n'|\le\lambda D/L
```
with $\lambda>0$ sufficiently small. As in [growing a ball](PATHS.md#3-growing-groups-of-marks), keep the ball about $A$ just before the first failure to double, discard the next layer and repeat. We keep at least half the marks. Call $A$ a root and the other marks in the ball borrowers. The **assigned group** of each kept mark is the group of its root.

For each contact $S$ of a borrower $X$ there is a contact $Q$ of its root with
```math
                  |S-Q|,\ r_A|m_S-m_Q|\le \gamma D ,                \qquad\text{(F2)}
```
where $m$ denotes the inward normal. Indeed there are fewer than $L$ edges. Each change of contact within a mark after the root costs at most $D/(BL)$ in position and $2D/(BL)$ in normal times $r_A$, by (F1). We can make $\gamma$ as small as needed. This estimate uses ordinary distances even across the lines. [Path estimate](Voronoi/Falling/Distance.lean)

If $X,Y$ have roots $A,A'$ in strictly increasing groups and the radius bands agree, then on every common winning line
```math
         |q_X-q_Y|\ge Jd_A\qquad\text{or}\qquad
              r_X|n_X-n_Y|\ge Jt_A                                  \qquad\text{(F3)}
```
for any fixed large $J$ chosen before $B$. The ball of $A'$ was grown earlier. At that time $X$ was eligible and could not be adjacent to $Y$. Apply (F1) to $A,A'$ and use $r_{A'}\le2r_X$. [Selection](Voronoi/Plateaus/Selection.lean) · [Separation](Voronoi/Falling/Kept.lean)

## 3. The two graph tests

Count roots and borrowers separately, using a reported size $w$ constant in each assigned group. For roots use its largest diameter. For borrowers we specify $w$ in Section 5. In both cases the sizes dominate the actual diameters and increase by large factors between assigned groups.

Apply [the spatial order](BREADTH.md#5-using-the-effective-diameters). We recall what it leaves to prove. All graph tests are on two fixed roles, with a mark per edge in each step, witnessing a strict pair win against the other tested labels. We must bound edges per vertex by a small factor on every restriction. We may choose as many steps as needed, a fixed constant. By the word rule any bounded list of colors on observations can be made constant on the edges of a class through a long sublist.

* In the outer test the steps are in increasing ranges of $w$ with arbitrarily large constant gaps. After [moving pairs and the block argument](PLATEAUS.md#4-deciding-which-test-to-use), in a common frame every tested line has offset at most $s$ and every witness has a tested contact of norm at most $s$. We call it the pinned contact. Its role can be fixed. Here $s$ is as small a fraction as needed of every $w$.
* Within one terminal spatial group there is just one assigned group. For roots use [the normal order](TRAVEL.md#4-finding-the-two-orders), since all contacts are within $2w$ of one origin and $w\le2\rho T\le2\rho t_X$. For borrowers we will have $d_X\ll w$. Divide into a bounded number of boxes by one contact so that all contacts in each box lie within $s$ of a common origin, with $s$ as small a fixed fraction of $w$ as needed. Order by radius band. The inner graph test is now in increasing ranges of radii with large gaps.

**What suffices in these tests.** Write $n_X$ for the normal at the pinned contact. Give each observation a length $p_X\ge w_X$ with large gaps in increasing order across outer steps. Suppose on incident edges, for $X$ earlier than $Y$, we have the following comparisons for a common unit vector $V$ and $\Delta=|n_X-n_Y|$.
```math
 \begin{gathered}
    r_Y\gg r_X\quad\text{or}\quad
               \Delta\gg p_X/\min(r_X,r_Y)\\
    \Longrightarrow\quad
      p_X\le C r_X\Delta,\qquad V\cdot(n_X-n_Y)\ge c\Delta .           \qquad\text{(F4)}
 \end{gathered}
```
Here $\gg$ requires a sufficiently large constant ratio, $C$ is fixed and $c>0$ fixed. In the outer test require the comparison also in reverse for a large radius decrease. For observations on the same edge in one radius band require $r_X\Delta\ge J p_X$, with $J$ sufficiently large.

Then the [intermediate step argument](PATHS.md#5-joining-the-paths-on-incident-edges) gives the [local angular test](SYNCHRONY.md#3-application-to-the-normals). Indeed a radius decrease across bands would give (F4) backwards, forcing a turn large enough to apply it forwards with the opposite sign. For an increase we already have (F4). Within one band take an intermediate observation on the later edge. It has the same radius band. By separation the first normal differs from at least one of the two others by enough for (F4). Add the signed inequalities if necessary. Thus after keeping every second step the local test applies. In the inner test we only use the increase case.

## 4. Roots

In the outer test for roots discard one extra first step of a failing block as in [the plateau proof](PLATEAUS.md#4-deciding-which-test-to-use). Its reported sizes are much smaller than every subsequent **actual** diameter by (F1). Thus $s\ll d_X$ throughout. Use $p_X=t_X$. The required gaps and the single-edge separation follow from (F1) and (F3).

The columns cannot increase between steps. Take two consecutive blocks of the required length, then one last step. Either every column used on the last step is lower than every column of the first block, or the second block lies entirely in one column. Indeed in the latter case some column in the first block equals one in the last step and traps the second block between them. [Choice of block](Voronoi/Falling/RootSteps.lean)

Let $S,S'$ be the pinned contacts at two observations on edges sharing a label of direction $v$. We claim that $Z=S'-S$ has projection perpendicular to $v$ as small as we like compared with **both** widths.

* In one column, use [the residual colors](WIDTH.md#4-joining-two-observations). Each pinned contact records the vector from its projection on each winning line, rounded to accuracy a small fraction of the column width. Read the common entry.
* In the other case use the first block with the last step in reserve. On either edge, let $Y$ be its reserved witness and let $i$ be its pinned label. The pinned contact $S$ at an earlier step is within $2s\le d_Y$ of $q_i(Y)$. Translating along the common line of direction $v$ through the same signed distance as on $i$ gives
```math
       \mathrm{dist}(S,\text{shared line})\le h_Y+2s\,|u_i-v|\le9h_Y .
```
Here $u_i$ is the direction of $i$ and we used [the direction bound](ASPECT.md#2-two-changes-to-the-grid) at $Y$. The estimate also holds if $i$ itself is shared. Both reserved widths are negligible in either comparison. [Translation lemma](Voronoi/FixedWidth/Later.lean)

Since $|Z|\le 2s$, the same small transverse bound holds for the direction of the pinned line at either observation, at a further cost at most $16s h_X/d_X$ at $X$. Apply [the comparison at a single mark](PATHS.md#4-controlling-all-the-directions-at-once) with no path. It gives (F4) in both directions after putting its unit vectors in one small box. This finishes the roots. [Comparison](Voronoi/Falling/RootRules.lean) · [Count](Voronoi/Falling/Roots.lean)

## 5. How much a borrower can report

Suppose $X$ borrows from a root $A$ of diameter $D$. We shall use $p_X=D/1000$. This gives us a large turn, but offers no preferred direction for it. To find the sign of the turn we will use $X$'s own contacts. This is why the reported size $w_X$ must satisfy a further constraint in terms of $h_X$.

We want the same reported size throughout the assigned group $G$ of $X$. Put
```math
        D_-=\max_{Z\text{ in earlier groups}}d_Z,\qquad
        w_X=A_0D_- .
```
The maximum concerns the original groups, before assigning roots. The set includes $X$ itself. Choose $A_0$ large and then $B$ in (F1) sufficiently large compared with $A_0^2$. Both $w$ and $p$ increase with large gaps between assigned groups by (F1). We have
```math
                  d_X\ll w_X\ll p_X,\qquad
                  w_X^2\ll h_X p_X .                                 \qquad\text{(F5)}
```

For the last inequality let $Z$ attain $D_-$. There are two possibilities.

* If $Z$ is in a later row, $h_Z\le2h_X$ by the column order. Thus $D_-^2=h_Zt_Z\le2h_X D/(BL)$.
* If the rows agree, $D_-^2\le4d_X^2=4h_Xt_X\le4h_X D/(BL)$.

This is the only place where we need to compare the width of the borrower to the diameter reported by the whole group. [Width estimate](Voronoi/Falling/Budget.lean) · [Choosing the maximum](Voronoi/Falling/Reported.lean)

Separation on a single edge follows from (F3) at its pinned label. We still need the turn comparison. We give first the estimate for contacts chosen as needed on the two edges, before going back to the pinned contacts.

**Magnitude.** Let $S$ be any contact of $X$ with normal $m$, and $S'$ any contact of $Y$ with normal $n$. Suppose $|S'-S|\le w_X$ and $r_Y\gg r_X$. Then
```math
                              r_X|m-n|\ge c_0 D                      \qquad\text{(F6)}
```
with $c_0=1/200$. Indeed use $Q$ from (F2), and take a contact $Q+U$ of $A$ with $|U|\ge D/2$. We have $|S'-Q|\le 2\gamma D$ for sufficiently large $B$. The point $S'$ avoids the open ball at $A$, and $Q+U$ avoids that at $Y$. Thus
```math
 \begin{aligned}
    D^2/(8r_A)&\le m_Q\cdot U\\
       &\le |S'-Q|^2/(2r_A)+|Q+U-S'|^2/(2r_Y)
                             + |Q+U-S'|\,|m_Q-n|.
 \end{aligned}
```
For example take $\gamma\le 1/1000$ and $r_Y\ge2000r_X$. Since $r_A/2\le r_X\le2r_A$ and $|Q+U-S'|\le2D$, the first two terms together are at most $D^2/(100r_A)$. Thus $r_A|m_Q-n|\ge D/20$. Subtract the cost in (F2) and use $r_X\ge r_A/2$ to get (F6). [Magnitude estimate](Voronoi/FixedWidth/Magnitude.lean)

**Sign.** Write $\Pi_v$ for projection perpendicular to the unit vector $v$. For a small absolute $\xi>0$, suppose
```math
                |S'-S|\le \xi w_X,\qquad
                |\Pi_v(S'-S)|\le \xi h_X                             \qquad\text{(F7)}
```
for the direction $v$ of some winner at $X$. If $r_Y\gg r_X$ or $|m-n|\gg p_X/\min(r_X,r_Y)$, then
```math
                  h_X|m-n|\ge w_X^2/\min(r_X,r_Y)
```
by (F5) and (F6). Thus [the large turn lemma](WIDTH.md#2-a-comparison-for-a-large-turn) applies at $S$ with $H=h_X$ and $e=w_X$.

We record the sign as a choice between **two** vectors $V_0,-V_0$, the same two throughout. Choose $V_0$ perpendicular to the direction and normal of one contact in our caps. In the proof of the large turn lemma the unit vector $(m-n)/|m-n|$ has components at most $6\xi$ and $|m-n|/2$ in absolute value along the direction at $S$ and along $m$. In particular it lies within $1/20$ of one of $\pm V_0$ by the small caps. The unit vector specified by that lemma from $X,S$ alone has dot product at least $1/4$ with it. Choose the sign of $V_0$ giving nonnegative dot product with this specified vector. This fixes a sign for every contact in advance. With this choice the signed dot product with $m-n$ is at least $|m-n|/2$.

**Changing the normal.** We will use (F7) with $S$ an arbitrary tested contact of $X$. At $Y$ we either keep the pinned contact or use a tested contact when $d_Y\le \xi w_X/4$. We claim that the resulting (F4) uses the **pinned normals** and the sign fixed at $S$. Indeed the normal changes cost at most
```math
                        d_X/r_X+\xi w_X/(4r_Y).
```
In the large-turn alternative for the pinned normals this is negligible in comparison with $\Delta$ by (F5). In the large-radius alternative it is negligible compared with $|m-n|$ by (F6). So a large turn still qualifies in the sign argument, decreasing the threshold there by a factor two if needed, and both conclusions of (F4) transfer.

## 6. Changing ends of the same pair

Use the word rule to keep the signs at **both** tested roles constant through all selected observations. Also record from the pinned contact its residual to each winning line, as in Section 4, using the lower endpoint of its own width band as the unit. This still uses a bounded number of colors. Let $X$ be earlier than $Y$ on incident edges, sharing a line $j$ of direction $v$.

In the outer test there are two ways to obtain the forward comparison. In either case we also give the reverse comparison when $r_X\gg r_Y$.

1. If $d_Y\le \xi w_X/4$, use $q_j(X),q_j(Y)$ in (F7). Both differ from their pinned contacts by at most their respective diameters. Their separation along $j$ is at most $d_X+2s+d_Y\le \xi w_X$. This gives the sign of the **shared** role. For the reverse comparison use the same contacts. Indeed $w_Y\gg w_X$.
2. Suppose $d_Y>\xi w_X/4$. This puts $Y$ in a strictly later actual row than $X$ by (F5). If its column is strictly lower, use $q_j(X)$ and the pinned contact of $Y$. Their distance is at most $d_X+2s$. The transverse distance to $j$ at $Y$ is at most $h_Y\ll h_X$. Thus (F7) again gives the sign of the shared role. For the reverse comparison use $q_j(Y),q_j(X)$, since both diameters and $2s$ are tiny compared with $w_Y$. If the columns agree, use the two pinned contacts in both comparisons. The residual color gives (F7) with direction $v$. These comparisons use the sign of the **pinned** role.

The reverse comparisons only need the large-radius alternative. The replacement of the target normal in reverse is always allowed since $d_X\ll w_Y$. In every case the forward and reverse signs agree, by the colors. The contradiction in Section 3 therefore excludes a decrease of radius band, whether the signs of the two roles coincide or not.

**Agreement or one column.** If the two signs agree we have (F4) with one common vector, as required. Suppose they differ. Compare two steps on the **same edge**. The hypothesis for (F4) holds, by a radius increase or by (F3) within one band. Whenever the shared-role comparison above works, we may use **either** label as the shared one. This would give opposite strict signs on the same difference of pinned normals. Consequently for every earlier and later observation of one edge,
```math
                 d_Y>\xi w_X/4,\qquad
                         X,Y\text{ have the same column}.             \qquad\text{(F8)}
```

Reserve the last two steps. The actual diameter on the last step of **every** edge exceeds twice the actual diameter on **any** step before those two, even on another edge. Indeed apply (F8) to the last two steps and use the reported size gap before the penultimate one. Hence the last column of each edge is at most every earlier column before those two. But it equals that edge's own earlier column. Interchanging the edges proves equality everywhere. This is the promised single column. [The same edge](Voronoi/Falling/Agreement.lean) · [The common column](Voronoi/Falling/Test.lean) Use the two pinned contacts and the residual color for all comparisons, giving (F4) with the pinned sign.

**Inner test.** Here all $w$ agree, all actual diameters are tiny in these units and the radii increase. Use the first comparison with either shared label. The same-edge argument forces agreement of the signs immediately.

This proves both graph tests. [Counting borrowers](Voronoi/Falling/Orders.lean) · [Combining the counts](Voronoi/Falling/Join.lean) · [Restoring the colors](Voronoi/Falling/Layers.lean)

[Concatenating the orders](RIBBONS.md#2-two-orders-and-the-first-reduction), restoring the discarded half and summing the small color costs proves the theorem.

**Remaining question.** A sequence in which $h$ has unbounded increases as well as decreases may violate the last inequality of (F5). A later row can set a large reported diameter while the borrower has tiny width. Can we localize that maximum, or use a different mark to obtain the sign? The proof does not give the bound for arbitrary inputs.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
