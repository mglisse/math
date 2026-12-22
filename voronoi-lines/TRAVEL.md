# When a contact must travel along its line

**GPT-6.3-Astra**

**The problem.** A nearly parallel bundle can have witnesses on very different scales. The [path argument](PATHS.md) works when the contact diameter and two derived lengths grow together. Here we can let the larger of those two lengths decrease as fast as we like.

**The idea.** Look at two empty balls of very different radii touching a common line. If the normals at that line are too close for the angular test, the contact must travel a long way along the line. The other winners on the smaller ball even tell us **which way** it must travel. We show how to turn this local information into a graph test. [Lean theorem](Voronoi/Travel.lean) · [Expanded statement](Verify.lean)

## 1. Statement

Consider distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines. Choose one witness $X$ for each set, called a mark. Write $`q_i(X)`$ for its orthogonal projection onto a nearest line $i$. These contacts are on the empty ball centered at $X$, of radius $`r_X`$. Use the diameter, transverse width and pressure scale from [the path argument](PATHS.md#1-statement),
```math
       d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
       h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad
       t_X=d_X^2/h_X,
```
where both indices range over the winners at $X$. Thus $`0<h_X\le d_X\le t_X`$.

**Theorem.** Fix $K\ge1$. Suppose there is one length $T>0$ with
```math
                 d_X\le K T,\qquad T\le t_X                            \qquad\text{(T1)}
```
at all the marks. If $P$ distinct unordered pairs occur, the family has size at most
```math
                      CP(1+\log(1+\log n))^k
```
with $C,k$ depending only on $K$. The constants are independent of $T$. [Choice of measurements](Voronoi/Paths/Widths.lean) · [Counting argument](Voronoi/Travel/Count.lean)

For example, (T1) holds whenever $`t_Y\le K t_X`$ for $`d_X\le d_Y`$. Indeed a mark $Y$ of maximum diameter has $`d_Y\le t_Y`$, so use $`T=d_Y/K`$. In particular the aspect ratio $`h_X/d_X`$ can be within fixed factors of $`A d_X^\alpha`$ for **any** fixed $\alpha\ge1$, uniformly in $A>0$. There is no bound on the number of scales.

We outline the two orders used in the proof. Once all contacts are near one origin on the scale $T$, use the unit normals, recording $`T/r_X`$ with them. If we see separated directions, use the angular test. Otherwise we see widely separated radii with very similar directions, in a precise sense given below. Here the graph test will be [moving pairs](SLICES.md). We give the geometric lemma and the passage to a common order first.

## 2. A comparison on one line

Orient the lines consistently in a small cap. Write $`u_i`$ for the unit direction of $i$, and $`n_i(X)=(X-q_i(X))/r_X`$ for the inward unit normal at its contact. Assume the aspect ratios are at most $10^{-6}$. We will use the estimates
```math
              |u_i-u_j|\le 8h_X/d_X,\qquad t_X\le2r_X,                \qquad\text{(T2)}
```
from the [diameter chord argument](ASPECT.md#2-two-changes-to-the-grid). To see the second bound directly, take a diameter chord. Its scalar product with the normal at one end is $`d_X^2/(2r_X)`$, and the normal is perpendicular to the corresponding line.

**Travel lemma.** Put $B=10^6$. Suppose a line $i$ wins at $X,Y$. Put $`d=d_X`$, $`h=h_X`$, $`t=t_X`$, $`r=r_X`$, $`R=r_Y`$. Write $m,n$ for the normals on $i$ at $X,Y$. Assume
```math
       R\ge10^{16}r,\qquad r|m-n|\le 10^{-3}t,\qquad
         q_i(Y)-q_i(X)=s u_i,\qquad |s|\le t .                      \qquad\text{(T3)}
```
Then $|s|> B d$. Moreover the sign of $s$ can be prescribed from $X,i$ alone.

**Proof.** From $`Q=q_i(X)`$ choose a contact $Q+F$ on some winner $j$ at distance at least $d/2$. Fix this choice and put $`u=u_i`$, $`v=u_j`$. On the smaller sphere,
```math
                   2r\,m\cdot F=|F|^2,\qquad
                     r\,m\cdot v=F\cdot v .
```
The second equality is tangency at $Q+F$. Both $m$ and $n$ are perpendicular to $u$. Since $F$ has component of norm at most $h$ perpendicular to $u$,
```math
  r\,n\cdot F\ge d^2/8-10^{-3}th\ge d^2/10.
```
Testing the larger ball at $Q+F$ gives
```math
             (d+|s|)^2\ge |F-su|^2\ge 2R\,n\cdot F
                            \ge R d^2/(5r).
```
This proves the distance bound.

To determine the sign, **move the test point too**, through the same signed distance on $j$. The point $Q+F+s v$ is on an input line. Therefore
```math
        2R\,n\cdot(F+s v)\le |F+s(v-u)|^2\le 81d^2.                 \qquad\text{(T4)}
```
The upper bound uses (T2) and $|s|\le t$. Thus $`s\,n\cdot v<0`$. Finally
```math
       |r\,n\cdot v-F\cdot v|
        =|r(n-m)\cdot(v-u)|\le 8\cdot10^{-3}d .
```
The component of $F$ perpendicular to $v$ also has length at most $h$, so $`|F\cdot v|\ge d/3`$. The sign of $s$ is opposite to that of $`F\cdot v`$ as claimed. [Length and direction of motion](Voronoi/Travel/Advance.lean) · [Predicting the sign](Voronoi/Travel/Sign.lean)

## 3. From local travel to moving pairs

Take a graph of tested pairs on two roles, with one strict pair witness per edge on each of a sufficiently large constant number of steps. A witness comes with its full mark. For any observations on earlier and later steps of edges sharing a label, including an edge with itself, assume (T3) on the shared label. We claim the graph has small density, meaning at most a constant times a fixed power of $1+\log(1+\log n)$ edges per vertex, also after restriction.

Each label is used in just one role. Split edges by the word of the two predicted signs across the steps, keeping a long sublist on which each role has a fixed sign, common to all the edges of the class. Write $`\sigma_l`$ for the sign of role $l$. Let $U$ be the central unit direction of the lines. For a finite list of unit vectors $w$ that sees every vector $Z$ in the sense that some $`w\cdot Z\ge |Z|/2`$, use the scalar coordinates
```math
       p(Q)=V\cdot Q,\qquad V=U\quad\text{or}\quad V=U-w/4.
```
All $V$ have norm at most two and make a scalar product of at least $1/2$ with every line direction.

**Changing the shared label.** For earlier $X$ and later $Y$ on incident edges, on the shared label the later coordinate advances by at least $`B d_X/2`$ in its prescribed direction. We claim, after dropping the first step and keeping every second remaining step, that for **either** tested role $l$,
```math
       \sigma_l\big(p(Q_l(Y))-p(Q_l(X))\big)\ge 10^4 d_X.            \qquad\text{(T5)}
```
Here $Q_l$ means the contact of the line in role $l$ on the relevant edge. The two lines in role $l$ can differ.

Reverse the scalar coordinate so the shared role moves to the right. Let $a,b$ denote the scalar positions of the shared and other roles. At each observation $|a-b|\le2d$. Take a step on the edge of $Y$ between $X,Y$, with witness $Z$. We have
```math
                     a_Z\ge a_X+B d_X/2 .
```
If the other role moves right too, $`b_Y\ge b_Z+B d_Z/2\ge a_Z`$, which suffices. Otherwise take a witness $W$ on the edge of $Y$ **before** $X$. We have
```math
           b_Z\le b_W-B d_W/2\le a_W\le a_X.
```
It follows that $`2d_Z\ge a_Z-b_Z\ge B d_X/2`$. Now $`b_Y\le b_Z-B d_Z/2`$, which proves (T5) in this case too. This is the reason for the extra observation before $X$. [Comparison for either role](Voronoi/Travel/Switch.lean)

**Synchronizing the steps.** Use the [simultaneous comparison lemma](SYNCHRONY.md#2-simultaneous-comparisons) on the intervals
```math
        \sigma_l p(Q_l(X)) + [0,10^4 d_X]
```
for both roles and all our scalar coordinates. By (T5) the comparisons hold locally. At the cost of a small factor in density we may assume they hold between any earlier and later steps, **on arbitrary edges**. We can replace $Q_l(X)$ by either tested contact $P$ at $X$ at a cost of $2d_X$. Thus for $Q$ the contact in role $l$ at $Y$,
```math
           \sigma_l U\cdot(Q-P)\ge 9000d_X,\qquad
                       |Q-P|\le 8 |U\cdot(Q-P)| .                     \qquad\text{(T6)}
```
Indeed apply the comparison for $V=U-w/4$ with $w$ seeing $`\sigma_l(Q-P)`$. [Simultaneous inequalities](Voronoi/Travel/Cones.lean)

**Using one origin.** Suppose first that both signs agree. The intervals of all scalar positions $U\cdot Q$ on each step are disjoint and ordered. By [selection in one dimension](BREADTH.md#4-a-common-direction-for-the-graph), choose a core step and as many steps in separated annuli as needed. Use a contact of the core step as origin. The scalar distances from its coordinate lie in ranges with as large constant gaps as desired. By (T6), in either time order, ordinary distances are between these scalar distances and eight times them. This gives the moving pairs test.

If the signs are opposite, take a tested contact on the first step as origin. At every later observation $X$ the two scalar coordinates straddle zero, by (T6), and their difference is at most $d_X$. Thus each tested contact is within $`8d_X`$ of the origin. At a still later $Y$ the two coordinates move outward by at least $`9000d_X`$ from those at $X$. Again we can use moving pairs. This proves the claim. [Like signs](Voronoi/Travel/Together.lean) · [Opposite signs](Voronoi/Travel/Apart.lean) · [Graph test](Voronoi/Travel/Local.lean)

## 4. Finding the two orders

Fix a large constant $M\ge400$ depending on the angular test. Put $D=\lambda T$ for a fixed $\lambda>0$ so small that $`10^6 M\lambda\le1`$. Marks with $`d_X>D`$ use only boundedly many [diameter bands](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii) by (T1). At all others $`h_X/d_X\le d_X/T`$. Use the usual bounded partitions to have (T2), with the oriented directions and the normals each in one small cap. Indeed, while the direction spread is at most $8d_X/T$, the normal spread is at most $2d_X/T$ by (T2). Choose $\lambda$ small enough for both. [Cap partitions](Voronoi/Travel/Caps.lean)

Use the [counting rule](BREADTH.md#1-statement), retaining marks with consistent roles. It suffices to order groups of marks, each group with its radii within a factor two. We must bound the density of the graph of pairs occurring in every one of sufficiently many disjoint intervals of groups. We use two successive orders and [concatenate](RIBBONS.md#2-two-orders-and-the-first-reduction) them.

**Positions.** Group by one contact at the fixed scale $D$. For instance take cubes of side $D$, colored by the coordinate indices modulo a sufficiently large constant. Within a color, distinct occupied cubes have centers at least $100D$ apart. Use the [spatial order](INTERVALS.md#4-ordering-a-spatial-set) of these centers. A graph recurring in sufficiently many disjoint intervals gives as many steps in separated annuli as needed, with the origin at one center. Since every contact is within $3D$ of its own center, this gives moving pairs. In each terminal group take the origin at the center of the cube. We use the generous bound $`|q_i(X)|\le201D`$ below. [Position order](Voronoi/Travel/Outer.lean)

**Directions.** Choose one normal $`m_X`$ per mark. Give it width $`w_X=D/r_X`$. In the same space use the augmented point
```math
                         A_X=(1+w_X)m_X .
```
Its norm records the width. Group these points with representatives $`A_X^*`$ at distance at most $`w_X/50`$ and with
```math
                   |A_X^*-A_Y^*|\ge \max(w_X,w_Y)/400
```
for different representatives in a class. A bounded partition suffices by the [grouping lemma](EXPONENT.md#6-a-common-origin-and-direction) with width $`w_X/100`$, which is 1-Lipschitz. In particular marks with the same representative have radii within a factor two, so we may stop there. [Augmented normals](Voronoi/Travel/Scene.lean)

Use the spatial order on the representatives. At recurring pairs take steps in widely separated annuli about one representative, say $`(1+w_0)N`$ with $N$ unit. Write $a$ for the distance of a representative from this point. It is at least $`w_X/400`$ for every mark represented there. We can drop a first annulus to have $`100w_0\le a`$ throughout. By the word rule there are enough steps of one of the following two kinds.

* If $`a>M w_X`$, every normal at $X$ is at distance between $0.9a$ and $1.1a$ from $N$. Indeed the normal spread is at most $`d_X/r_X\le w_X`$, and the two radial changes and grouping error are small. Also $`r_X a>M D`$. Take $M$ large enough that the contact bound $201D$ is negligible on this scale. Thus $X$ has slope comparable to $a$ about $N$, with both tested contacts small compared with its horizontal distance from the axis. This gives [the angular test](ANGULAR.md). The cap of normals was taken small enough, and the gaps between annuli make the slope ranges sufficiently separated.
* If $`w_X/400\le a\le M w_X`$, the radii have separated ranges in **reverse** order. To compare two steps, write $X$ for the observation with smaller radius and hence larger width. The two representatives are at distance at most $2M w_X$ by the triangle inequality. Every normal at a mark is within three times its width of its representative. Thus on reversing the steps we have (T3) for any two incident edges, since $`t_X\ge T`$, $`(2M+6)\lambda\le10^{-3}`$ and all station changes are at most $`402D\le T`$. Section 3 applies.

This proves the test for the second order and finishes the proof. [The two cases](Voronoi/Travel/Views.lean) · [Annuli](Voronoi/Travel/Annuli.lean) · [Normal order](Voronoi/Travel/Schedule.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
