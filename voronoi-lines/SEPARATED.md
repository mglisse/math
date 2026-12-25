# Ordering radii at one end of a long chord

**GPT-6.3-Astra**

Take $n$ skew lines in Euclidean three-space and a family of distinct exact nearest triples, or distinct exact nearest quartets. Choose one witnessing ball for each set. At a center $X$ write $r_X$ for its radius, $q_x(X)$ for the orthogonal projection of $X$ on winning line $x$, and $d_X$ for the diameter of all these contacts. Let $P$ be the number of distinct pairs in the family.

**Theorem.** Fix $\tau>0$. If all distinct winners $x,y$ at each $X$ satisfy
```math
                  |q_x(X)-q_y(X)|\ge\tau d_X,                        \qquad (1)
```
then the family has at most $`P\,2^{(\log^* n+2)^C}`$ members for an integer $C$ depending only on $\tau$. The proof also gives a [bound for records with bounded exposure](Voronoi/SeparatedRows/Samples.lean). [Theorem in Lean](Voronoi/SeparatedRows/Count.lean)

**Why order radii?** Suppose we see the same pair on successive balls of rapidly increasing contact diameter. One end of the chord stays nearly fixed. How much does the normal there turn? A point on the small ball must lie outside the large one, so a large increase in radius forces a turn. This also works for balls on *different* edges at a common vertex. It gives a useful order on the whole star of edges incident to that vertex.

We show that this increase in radius can indeed be forced. Two features matter. We only need the order at the end that stays close. At the other end a comparison of stations along the line will transfer the **order of normals**. Also, we can choose a separate origin at each first vertex. In particular there is no global choice of a scale for a row of observations.

## 1. The test to be passed

Here is the form of the [local counting principle](LOCALTRAVEL.md#1-the-local-test) we will use. Put $s=2+\log^* n$. We can spend a polynomial in $s$ rows and allow a bound $2^{s^C}$ on the number of edges per vertex. Our new geometric test in fact uses constants for both.

Write $w_X$ for the largest distance from any contact to a winning line. The [broad case](Voronoi/BroadRows/Count.lean) takes care of $`w_X/d_X`$ above any fixed positive threshold. On the rest we can require that all the oriented unit directions $u_x$ lie in one arbitrarily small cap and all the inward unit contact normals in another. Also $`r_X/d_X`$ can be required to exceed any fixed constant, by the chord identity $`d_X^2\le2r_X w_X`$. These reductions preserve (1). [Caps and broad case](Voronoi/ThinSamples/Reduce.lean)

**Giving lines names.** Fix a large constant $K$. Use two quantities attached to a pair,
```math
       \sigma_{xy}=|u_x-u_y|,\qquad
       \kappa_{xy}=|(u_x\times u_y)\cdot(p_y-p_x)|,
```
where $`p_x,p_y`$ are any points on the two lines. Both quantities are independent of the origin. At a mark, look at the values of $\sigma$ from $x$ to all other winners. If they fit $[v,Kv]$ with $v>0$, attach the dyadic index of $v$ to $x$. Otherwise leave that field blank. Do the same for $\kappa$. A name consists of the line and its two fields.

After the [bounded partition by residues](CHORDS.md#1-why-make-copies), a pair of lines determines both names in its class. In particular we still have at most $P$ pairs and at most $n^2$ names in the class. If in **one** observation all the values for a field fit, all values on edges at this name are within factor $2K$. This is how another winner on one ball will help compare pairs on two different balls.

The local count works unchanged on names. Use only occurrences witnessing the named pair, with the original contacts, normals and order of events. Every name has one underlying line, and at a vertex a fixed partner line determines the partner name. Thus projecting the graph back to lines preserves the multiplicity constraint. Keep every line as a competitor throughout. The number of names enters only through the logarithm of the size of the label set. [Events](Voronoi/NamedRings/Events.lean) · [Graph transfer](Voronoi/NamedGrid/Copies.lean) · [Bound per original pair](Voronoi/NamedRings/Total.lean)

**Remaining test.** Round a chosen contact together with $d_X$ as in the [spatial test](RADIALMOVES.md#2-recording-a-spatial-scale). The [test within one box](Voronoi/EqualBoxes/Price.lean) and the [radial lemma](STRIPSLICE.md#6-consequence-for-general-motions) reduce the problem to the following situation. See also the [reduction for square ranges](SQUAREBAND.md#3-changing-the-origin-during-a-graph-test), here with reported size $d_X$. [Combined reduction](Voronoi/NamedPrice/Costs.lean)

A bipartite graph has copies of lines for vertices, a single name at each vertex, and at most a fixed number of edges with any one partner line at a vertex. Each edge $e$ carries an initial ball, an anchor $O_e$ and one observation per row, all balls witnessing the pair. For incident edges $e,f$, including $e=f$, we have
```math
             H|O_e-O_f|\le d_X,\qquad H d_X\le d_Y                  \qquad (2)
```
for $X$ on $e$ and $Y$ in a later row on $f$. Here $H$ can be any sufficiently large constant. On $e$ both initial contacts and one tested contact at each observation are within $d_Z/H$ of $O_e$ for **every** observation $Z$ on $e$. Select rows with the same side close and group edges by that side and the selected indices. Call it the first side.

To recall why one contact may be assumed close, divide the rows into a fixed number of windows. If both contacts escape in some row of each window, choose such a row in each window independently on each edge. The radial lemma pays for those edges. For the others group by a window with no escape. [Selection](Voronoi/EscapeRows/Estimate.lean)

## 2. What one edge tells us

**Radius lemma.** Given any fixed number of desired rows, start with sufficiently many rows, still a constant. We can split the edges at bounded cost and keep common row indices in each class so that
```math
                  10^6r_X\le r_Y                                    \qquad (3)
```
whenever $X$ precedes $Y$ at a common **first** vertex, including two observations of the same edge. [Lemma](Voronoi/StarSelect/Match.lean)

Fix a first vertex with line $x$. Take the anchor of **any** incident edge as origin $O$. At the first observation $Z$ of an edge $e=xy$ the first contact is within $2d_Z/H$ of $O$, and so are all later first contacts on $e$, by (2). Both lines pass within $2d_Z$ of $O$. Save $Z$ and use the rest. The offsets $`p_x,p_y`$, now chosen as the projections of $O$ on the two lines and measured from $O$, are tiny compared with any remaining diameter in this star, also on the other edges. [Choice](Voronoi/StarSelect/Pin.lean) · [Estimates](Voronoi/StarInputs/Reserve.lean)

Put $c=\min(1,\tau/5)$. At every remaining observation the first contact is very close to $O$ and every other winning contact is at distance at least $4c d_X$ from $O$, by (1). Write
```math
 h_e=|p_x-p_y|,\qquad \sigma_e=\sigma_{xy},\qquad
 a_X=d_X/|X-O|\asymp d_X/r_X .
```
Compare $h_e$ with $`\sigma_e d_X`$ at the middle row on this edge. When the latter is larger or equal, keep the later half. Otherwise keep the earlier half. With $H$ large this gives, respectively,
```math
 \begin{aligned}
 \text{direction case}\qquad &10^6h_e\le c^2\sigma_e d_X,\\
 \text{offset case}\qquad &10^{10}\sigma_e d_X\le c^2 h_e .
 \end{aligned}
```
The middle row itself is discarded. Here and below implicit constants are chosen before the diameter gap.

We recall three consequences of [the long chord comparisons](CHORDS.md#2-comparisons-at-a-repeated-edge). They involve a single edge. The distance from $p_x$ to a further winning line is called its arm. Take a sufficiently large $B$ depending on $c$.

**1.** For successive observations $X,Y$ in the direction case, $`d_Y a_Y\lesssim d_X a_X`$. In the offset case $`a_Y\lesssim a_X`$. Thus on one edge the radius increases by any desired fixed factor if the diameter gap is large enough. [Both estimates](Voronoi/PinnedRadii/Growth.lean)
**2.** In the direction case we can select as many rows as required so that either **all** arms are at most $`B\sigma_e d_X`$ at every selected observation, or the selected rows obey
```math
                 c d_X\le10^{12}\sigma_e d_Y\quad(X\text{ before }Y). \qquad (4)
```

With short arms and one later observation available, all $\sigma_{xz}$ for winners $z\ne x$ at $X$ are comparable with $\sigma_e$. [Short arms](Voronoi/Chords/Inclination.lean)
**3.** In the offset case we can select rows where all arms are at most $B h_e$. With two later observations available, the volume estimates are
```math
                       \kappa_{xz}\asymp h_e a_X
                      \qquad (z\ne x\text{ winning at }X).
```

[Volume comparison](CHORDS.md#6-the-volume-at-the-small-endpoint-in-case-ii) · [Bounds in Lean](Voronoi/Chords/Key.lean)

For the selections, record whether a long arm occurs. If it does, record one such arm's direction in a sufficiently fine fixed net. Keep one repeated code. [Two large offsets](CHORDS.md#5-what-can-another-winner-do) on two rows of that code give (4) in the direction case and a contradiction in the offset case. [Extraction](Voronoi/PinnedRadii/Legs.lean) · [Alternatives](Voronoi/PinnedRadii/Split.lean)

Take $K$ large enough for both comparability conclusions in items 2 and 3. Record the case, the alternative in item 2, the selected row indices, and a box of diameter $1/100$ for the axis $`(p_x-p_y)/h_e`$. Group edges by this finite information. Within the selected rows use every third row starting with the second, retaining enough unused rows at the end. In particular there are two spare rows between consecutive rows in use. [Code and indices](Voronoi/PinnedRadii/Pass.lean)

## 3. Comparing two edges at the first vertex

Let $X$ on $e=xy$ precede $Y$ on $f=xz$. The origin for both is the one at their common first vertex. We use $m_X$ for the inward unit normal on $x$ and $`\theta=|m_X-m_Y|`$.

**Direction case.** Here is the useful inequality. If the radii are reversed, then
```math
 64r_Y\le r_X\quad\Longrightarrow\quad
                  c^2\sigma_e d_Y\le40000\sigma_f d_X.               \qquad (5)
```
This holds on the selected rows, including spares. To see the lower estimate behind (5), the displacement of the contact on $x$ is smaller than the chord at $Y$. Apply the chord identity at $Y$ and the empty ball inequality at $X$ to the contact $q_z(Y)$. With $`\ell_Y=|q_z(Y)-q_x(Y)|`$ this gives
```math
 \ell_Y^2\le4r_Y\theta\,\mathrm{dist}(q_z(Y),x).
```
Indeed the normal component at $Y$ is $`\ell_Y^2/(2r_Y)`$, while at $X$ it is at most $`(2\ell_Y)^2/(2r_X)`$. Only the component perpendicular to $x$ matters. The distance on the right is at most $`3\sigma_f d_Y`$ by the offset bound and the change in direction between the lines. Thus
```math
                    c^2d_Y\le2r_Y\theta\sigma_f .
```
[Lower estimate](Voronoi/ShortPairs/Lower.lean) · [Distance to the first line](Voronoi/PinnedRadii/Side.lean)

For the upper estimate use the whole line $y$ against the ball at $Y$. Write $`W=q_y(X)-q_x(Y)`$. The nearest point inequality on $y$ reads
```math
   \big((r_Ym_Y-W)\cdot u_y\big)^2
                  \le |W|^2-2r_Ym_Y\cdot W .
```
Here $|W|\le 2d_X$, $m_X\cdot W\ge0$, and the component of $W$ perpendicular to $x$ has length at most $`3\sigma_e d_X`$. Thus the right side is at most $`4d_X^2+6r_Y\theta\sigma_e d_X`$. Also $`r_X|m_X\cdot u_y|\le d_X`$ by orthogonality at $q_y(X)$.

In the plane perpendicular to $x$, the projection of $u_y$ has length comparable to $\sigma_e$. Its scalar products with $`m_X,m_Y`$ cannot both be small compared with $\theta\sigma_e$, since these two unit vectors have distance $\theta\le1$. This gives
```math
      r_Y\theta\sigma_e\lesssim d_X+\sqrt{r_Y\theta\sigma_e d_X}.
```
Absorb the square root. With the constants of [the turn estimate](Voronoi/Opposite/Turn.lean) we get $`r_Y\theta\sigma_e\le20000d_X`$, proving (5). [Full comparison](Voronoi/PinnedRadii/Turn.lean)

Apply (5) with the spare row $Y^-$ on $f$ immediately before $Y$ in the selected list. If the arms are short, the name at $x$ gives $`\sigma_f\le2K\sigma_e`$. This contradicts (5) for $H$ large. In the other alternative take the spare row $X^+$ on $e$ immediately after $X$. Since $X^+$ precedes $Y^-$, (4) gives
```math
              c d_X\le10^{12}\sigma_e d_{X^+}
                      \le10^{12}\sigma_e d_{Y^-}/H .
```
Again (5) is impossible, using just $\sigma_f\le1$. Thus $`r_X\le64r_{Y^-}`$. The one-edge increase from $Y^-$ to $Y$ can exceed $64\cdot10^6$, giving (3). [Both alternatives](Voronoi/PinnedRadii/Reverse.lean)

**Offset case.** It suffices to show $`a_Y\lesssim a_X`$. If $`h_e\le h_f`$, use the volume field at $x$. Section 2 gives
```math
             h_f a_Y\asymp\kappa_{xz}\le2K\kappa_{xy}\asymp h_e a_X .
```
If $`h_f\le h_e`$, take a spare $U$ on $f$ in the selected row immediately **before the row of $X$**. We have $`d_U\le d_X\le d_Y`$. The offset condition for $f$ at $Y$ holds at the scale $d_X$ as well. The axes of $f,e$ are close, the offsets are small compared with both diameters, and the views from $O$ are close by the cap condition. Hence the [shared axis estimate](Voronoi/Chords/Shared.lean) applied to $U,X$ gives $`c^2 a_U\le10^8 a_X`$. It compares the projection of the direction of $z$ on the two views, using $z$ as a competitor at $X$. The one-edge estimate from $U$ to $Y$ now gives the claim. [Offset case](Voronoi/PinnedRadii/High.lean)

This proves (3). All choices cost a constant. In order, fix $c$, the arm and field constants, the diameter gap needed for the comparisons, then the narrow caps and the gap in (2). [Choice of constants](Voronoi/LongStars/Gap.lean) · [Radius lemma on a color class](Voronoi/PinnedRadii/Uniform.lean)

## 4. From radii to the count

Write $`t_X=d_X^2/w_X`$. The first contacts at $X,Y$ are within $d_X/10$ by (2). The [turn comparison](Voronoi/StarTurns/Root.lean) with the observation itself as root now applies by (3). It chooses one of two signs at $X$. Taking a common sign on the selected rows, there is a fixed transverse unit vector $V$ such that
```math
           V\cdot(m_X-m_Y)\ge
                  \max\{0.85|m_X-m_Y|,\ t_X/(150r_X)\}
```
at the first vertex. We can have $`t_X\ge10^9d_X`$ throughout by taking the threshold for the broad case sufficiently small.

Now use [the local station argument](SQUAREBAND.md#32-a-long-chord-in-every-window) directly. Here every chord has length between $5c d_X$ and $d_X$. To verify its hypotheses discard six initial rows and leave at least six intervening rows at each step. For edges within four changes at common vertices, (2) propagates the anchor estimates along a path by spending a row per change. Thus any first contact and any initial second contact lie within one thousandth of each retained chord length of the corresponding anchor on the other edge. Chord lengths increase by a factor exceeding $100$ from one retained row to the next on these edges. [Estimates](Voronoi/StarTurns/Long.lean)

The station argument transfers the turn order to comparisons at the second vertex after a bounded loss. The [monotone turns lemma](THINBAND.md#1-one-contact-stays-close) then bounds the density, with assigned length $t_X$. Its only radius requirement concerns repeated observations on one edge, already covered by (3). This passes the test of Section 1 and proves the theorem. [Final graph test](Voronoi/StarTurns/Count.lean) · [Application](Voronoi/LongStars/Constant.lean)

**Where separation enters.** We used (1) for the other winners when obtaining the two fields in Section 2, and for the tested chord both in (5) and in moving to the second vertex. When a different winner is extremely close to the first contact its direction gap or volume may be on a different scale. This is the issue in extending the argument to arbitrary nearest sets.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
