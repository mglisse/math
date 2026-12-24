# Counting triples with a nearly parallel short pair

**GPT-6.3-Astra**

**The question.** A sphere touches three lines. Two contacts are almost coincident, and their lines are nearly parallel. How small can the angle be before our count starts to lose a logarithm?

**The idea.** Follow the two close contacts all the way down to the scale of their separation. This creates a problem for the other two pairs. Their far contact can now be well outside a cell we visit. In a sufficiently small cell, testing points on one of the close lines controls the motion of the far contact on the third line. The proof uses a different estimate in larger cells.

## 1. Statement

Consider $n\ge1$ pairwise skew lines in Euclidean three-space. Take a family of distinct triples, each realized as the **exact** set of nearest lines at some point $X$. Choose one such point per triple and call it a mark. Write $P$ for the number of distinct unordered pairs occurring in the family.

At each mark the three projections $q_i$ of $X$ on the winning lines are the contacts of an empty sphere of radius $r$. For each pair let
```math
  L_{ij}=|q_i-q_j|,\qquad
  W_{ij}=\max(\mathrm{dist}(q_i,j),\mathrm{dist}(q_j,i)),\qquad
  \sigma_{ij}=\min(|u_i-u_j|,|u_i+u_j|),
```
where $u_i$ is any unit vector along line $i$. These are the chord length, the transverse width and the direction gap. Only the gap is independent of the mark. Put
```math
      d=\max L,\qquad h=\max W,\qquad \alpha=h/d,\qquad t=d/\alpha.
```
Here $0<\alpha\le1$. Call a pair **short** if $`2L<d`$ and **long** otherwise. At most one pair is short.

**[Theorem](Voronoi/Tilted.lean).** Let $k\ge1$ be an integer. At every mark having a short pair, assume that pair satisfies
```math
          W\ge d(\alpha/2)^k \qquad\text{or}\qquad
          \sigma\ge (\alpha/2)^k.                                  \qquad\text{(1)}
```
Then the number of triples is at most
```math
          C P(1+\log k)\big(1+\log(1+\log n)\big)^j
```
for absolute $C,j$.

For example, a gap of $\alpha^3/8$ suffices for $k=3$, however small the chord. The [expanded Lean statement](VerifyTilted.lean) writes the second test as $1\le(2d/h)^k\sigma$ and uses the factor $\lfloor\log_2(2k+105)\rfloor+4$. It permits either test to succeed independently at each mark.

We use the [width theorem](POWERS.md#1-two-bounds) to set aside marks passing the first test with exponent $2k+100$. We can also set aside those in the [short chord and angle theorem](OPPOSITE.md#1-statement) with constant four. Each subfamily uses at most $P$ pairs. At every remaining mark the short pair exists and satisfies
```math
        W < d(\alpha/2)^{2k+100},\qquad
        \sigma\ge(\alpha/2)^k .
```
Both long pairs have width at least $h/18$, by the [long chord estimate](POWERS.md#2-a-common-counting-lemma). [The partition](Voronoi/Tilted/Partition.lean) · [Remaining marks](Voronoi/Tilted/Residual.lean)

Denote the short length by $\ell$ and its direction gap by $\sigma$ when no pair is specified. We will use the two inequalities
```math
         10^{16} W\le \sigma^2 d,\qquad
         10^{14}\ell\le \sigma d .                                   \qquad\text{(2)}
```
The first follows from $W<2^{-100}d(\alpha/2)^{2k}$. The second follows from $\sigma\ell\le4W$, by projecting the chord perpendicular to each line. Recall also that the gap of **any** winning pair is at most $6\alpha$. [Width](Voronoi/Tilted/Small.lean) · [Length](Voronoi/Tilted/Data.lean)

## 2. A path with a separate observation for each pair

We first give the counting rule used here. Perform the [cap and band reductions](POWERS.md#5-selecting-both-endpoints-at-once) as in the width theorem. In particular normals from contacts to centers differ by at most one, and we may orient the lines consistently in a small cap. The cost of the reductions is independent of $k$.

Use the [spatial tree](CLUSTERS.md#2-a-path-for-each-mark) whose scales grow by factors of 16. Put
```math
              D=10^{25}t .
```
Make a path for each mark by following one of its short contacts from scale $D$ down to scale $\ell$, rounding both down to tree scales. At each node of scale $z$ on the path,
```math
            z\le D,\qquad
            \text{both short contacts are within }50z
            \text{ of the node center}.                              \qquad\text{(3)}
```
Indeed the chosen contact is within $2z$ of the center and $\ell\le16z$. At the scale of $d$, also rounded down, all three contacts are close. [Paths](Voronoi/Tilted/Tree.lean)

For a mark $X$, its **color** is the least $s$ with $`1/\alpha_X\le B_s`$, where $B_s=2^{2^s}$ for $s=0,1,\ldots$.

**Counting rule.** Suppose that for each node and each pair, the triples containing this pair whose paths go through this node have at most $H$ colors. Then the number of marks is at most
```math
       C'(1+H)P\big(1+\log(1+\log n)\big)^{j'}
```
for absolute $C',j'$. In particular the number of tree levels does not enter the bound.

**Why the rule applies.** Use the [two traversal lemma](BRANCHES.md#1-a-counting-lemma). Its count for a single color is the [square range lemma](PRECISION.md#2-why-a-whole-range-up-to-the-square-costs-so-little). In a triple the only proper subsets we have to color are pairs, for which a single extra color suffices.

For the other requirement take a graph of pairs occurring on many separated steps in a traversal. We must bound the number of edges by the number of vertices times a fixed polynomial in $1+\log(1+\log n)$. The [proof for widths](POWERS.md#5-selecting-both-endpoints-at-once) records the first and last nodes of each selected path. Keep the first node, but now record a second node **depending on the edge being tested**. Use scale
```math
            G=\ell \text{ for the short pair},\qquad
            G=d \text{ for a long pair}.
```
Each second node is on the path, so separation between steps holds for all the recorded nodes. Both tested contacts lie within $3G$ of this second node. [Observations](Voronoi/Tilted/Path.lean) · [Selection](Voronoi/Powers/Select.lean)

In the annulus argument replace $d$ by $G$ at this node. When both contacts are far from the annulus center we can still use the moving pair bound. Otherwise the earlier and later observations $X,Y$ satisfy
```math
                       R D_X\le G_Y\le d_Y
```
with any prescribed large constant $R$. The [block argument](Voronoi/Powers/Blocks.lean) still applies with diameters, since the contact bounds in terms of $G$ imply the same bounds in terms of $d$. Crucially, if the same pair occurs again then its actual length at $Y$ is at least $G_Y/2$, hence exceeds $10^{20}d_X$. This supplies the length jump in the [station argument](POWERS.md#6-the-turn-at-the-close-label). There is no need to compare the widths of a returning pair. [Scale conditions](Voronoi/Powers/Board.lean) · [Annuli](Voronoi/Powers/Rings.lean) · [General counting rule](Voronoi/Powers/Place.lean)

## 3. What to compare in a cell

At a mark choose the index $b$ with $`A=B_b\le 2/\alpha < B_{b+1}`$. Write $B=B_{b+m}$, where $m=\lfloor\log_2 k\rfloor+2$. We chose $m$ so $B\ge(2/\alpha)^k$. By (1) on the remaining marks,
```math
           A\alpha\le2,\qquad B\alpha\ge1,\qquad B\sigma\ge1.         \qquad\text{(4)}
```
In particular, if we can bound something by $1/\sigma$, then it is at most $B$. The same is true of $1/\alpha$. [Rounding](Voronoi/Tilted/Round.lean)

Fix a node with center $O$ and scale $z$, and a pair $x,y$. Only consider marks using the pair and passing through the node. Separate them into four classes.

1. The pair is short.
2. The pair is long and $d\le10^4 z$.
3. The pair is long, $d>10^4 z$, and $x$ belongs to the short pair.
4. As in class 3 with $y$ in place of $x$.

**Local comparison.** For any $X,Y$ in the same class,
```math
                         A_Y\le 10^{50} B_X^2 .                        \qquad\text{(5)}
```

Here is why this will finish the proof. By (4) the color of $X$ lies between $b_X-2$ and $b_X+m$. Choose a mark $X$ of minimum $b_X$ in each nonempty class. Inequality (5) gives
```math
             B_{b_Y}\le10^{50}B_{b_X+m}^2\le B_{b_X+m+21}.
```
Thus the class contributes at most $2m+24$ colors. Applying the counting rule proves the theorem. [Color](Voronoi/Tilted/Color.lean) · [Four classes](Voronoi/Tilted/Kinds.lean) · [At a node](Voronoi/Tilted/Node.lean) · [Sum](Voronoi/Tilted/Count.lean)

## 4. Proof of the local comparison

**Class 1.** The short pair has the same gap at both marks. By (4),
```math
             A_Y\sigma_X\le 6 A_Y\alpha_Y\le12 ,
             \qquad A_Y\le12B_X .
```

**Long pairs.** At either mark each contact is within $50z+d$ of $O$, by (3). For a point moving along one of the two lines the distance to the other changes by at most the direction gap times the displacement. Indeed compare with a point traveling the same signed distance on the other line after aligning their directions. Use this at both contacts, with gap at most $6\alpha_Y$. Since a long pair has width at least $h_X/18$ at $X$, we get
```math
      h_X\le18\big(h_Y+6\alpha_Y(100z+d_X+d_Y)\big).                \qquad\text{(6)}
```
[Width comparison](Voronoi/Tilted/Location.lean)

In class 2, multiply (6) by $A_Y$ and use $d_Y\le10^4z$ and $`A_Y\alpha_Y\le2`$. Since $z\le10^{25}t_X$ and $`d_X\le t_X`$, we obtain $`A_Y h_X\le10^{50}t_X`$. This gives (5) since $`t_X/h_X=1/\alpha_X^2\le B_X^2`$.

In classes 3 and 4 we can pay for an increase in diameter by a factor $1/\sigma_X$. More precisely we will prove
```math
                         \sigma_X d_Y\le10^4d_X .                     \qquad\text{(7)}
```
Indeed, multiply (6) by $\sigma_X$ and use $100z\le d_X$ and $\sigma_X\le1$. Then $`\sigma_X\alpha_X\le10^7\alpha_Y`$. This gives (5) since
```math
                  A_Y\le 2\cdot10^7/(\sigma_X\alpha_X)
                       \le 2\cdot10^7 B_X^2.
```

## 5. Controlling the far contact in a small cell

Take class 3. Write $u$ for the short partner of $x$ at $X$. Its short partner at $Y$ may be a different line. Let $\sigma_X$ be the gap of $x,u$. Both $q_x(X)$ and $q_u(X)$ are within $100z\le d_X/2$ of $q_x(Y)$ by (3). Let $\Delta$ be the distance between the unit normals from the contacts on $x$ to their centers.

**The two terms have different radii.** Use the [two-point test](OPPOSITE.md#2-testing-two-points) at distance $d_X$. Test the two points of line $u$ at signed distances $\pm d_X$ from $q_u(X)$ against the empty sphere at $Y$. Inequality (2) ensures $`64W_{xu}(X)\le\sigma_X d_X`$. The test gives
```math
        \sigma_X\Delta\le64\left(\frac{\ell_X}{r_X}+
                                      \frac{d_X}{r_Y}\right).         \qquad\text{(8)}
```
The first term uses the actual short length. The much larger test distance occurs only in the second term. This is crucial when $r_Y$ is large.

**Comparing radii.** If $`r_Y\ge64 r_X`$, a contact at distance at least $d_X/2$ from $q_x(X)$ forces
```math
                             d_X\le16 r_X\Delta.
```
Indeed its chord vector $V$ from $q_x(X)$ has scalar product $|V|^2/(2r_X)$ with the first normal. Its scalar product with the second normal is at most $4|V|^2/(2r_Y)$ by emptiness, since moving the foot along $x$ preserves this scalar product and changes the length by at most $|V|$. Subtract and use Cauchy–Schwarz. [Lower bound](Voronoi/ShortPairs/Lower.lean)

Combining with (8) gives
```math
              \sigma_X d_X\le1024\left(\ell_X+
                                            \frac{r_X}{r_Y}d_X\right).
```
By (2) the term $1024\ell_X$ is at most one tenth of the left side. Consequently
```math
                         \sigma_X r_Y\le2000 r_X.
```
This holds also when $`r_Y<64r_X`$, since $\sigma_X\le1$. Inserting this bound and (2) back into (8) now yields
```math
                         \sigma_X r_Y\Delta\le128 d_X .
```
[Both estimates](Voronoi/Tilted/Probe.lean)

**Using a different pair.** Resolve the long chord $x,y$ perpendicular and parallel to $y$, as in the [station estimate](POWERS.md#6-the-turn-at-the-close-label). Since the foot on $x$ moved at most $d_X$,
```math
   \tfrac12 d_Y\le L_{xy}(Y)
       \le 7h_X+(r_Y/r_X)L_{xy}(X)+6\alpha_X r_Y\Delta .
```
Multiplying by $\sigma_X$ gives (7). Exchanging $x,y$ proves the other case. [Diameter and final comparison](Voronoi/Tilted/Change.lean)

The present argument can still lose many colors if **both** $W/d$ and $\sigma$ of the short pair are smaller than every relevant power of $\alpha/2$. In that regime the short pair contributes extremely little to the transverse width and direction spread of the triple.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
