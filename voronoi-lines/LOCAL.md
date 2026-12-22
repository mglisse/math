# Comparing pressure only for nearby contacts

**GPT-6.3-Astra**

**The problem.** A condition on the thickness of a cluster of contacts should not force any restrictions on another cluster very far away. The [station proof](STATIONS.md) still made such comparisons when choosing an order.

**The idea.** Put the contact sets in a tree of spatial cells. Rank a mark by the number of disjoint pressure intervals above it on the path to the root. When a small mark takes its scale from a larger one, the smallest cell of the larger mark's rank that still contains the small one tells us how far to look for other marks using that rank.

## 1. Statement

Consider a family of distinct sets of three or four lines out of $n\ge1$ pairwise skew lines, each realized as the exact set of nearest lines to some center $X$. Choose one such center per set and call it a mark. At $X$ the winning lines touch the empty sphere of radius $r_X$. Write $q_i(X)$ for the orthogonal projection of $X$ onto a winning line $i$. Use the diameter $d_X$, transverse width $h_X$ and pressure scale $t_X$ given by
```math
 d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
 h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad t_X=d_X^2/h_X,
```
with the maxima over the winning lines. Write $P$ for the number of distinct pairs in the sets.

**[Theorem](Voronoi/Local.lean).** Fix $K\ge2$. Suppose $`t_X\le K t_Y`$ whenever $`K d_X\le d_Y`$ and the union of the two contact sets has diameter at most $1024d_Y$. Then the number of marks is at most
```math
                      C P (1+\log(1+\log n))^k
```
for constants depending only on $K$.

The two marks need not share a line. The proof uses the hypothesis only in Section 2. In particular there is no restriction on how the pressure varies between distant regions.

## 2. A rank for each mark

Use the [same reductions](STATIONS.md#1-statement) as before. We take $`d_X/t_X`$ as small as needed and put the line directions, after orientation, in one small cap. The inward normals at all contacts lie in another small cap. Different radius bands have large constant gaps. [Caps and thinning](Voronoi/Local/Caps.lean)

Let $L$ be a positive integer of order $1+\log n$ with $2^L$ larger than the number of marks. After coloring the dyadic diameter indices by residues, diameters in different bands differ by factors larger than $FL$. Here $F$ can be taken as large a constant as needed. The cost is $O(1+\log L)$ colors. Call the lower endpoint of the band of $X$ its row size $D_X$, so $`D_X\le d_X\lt 2D_X`$.

Use [a bounded family of nested grids](ANCHORS.md#2-a-small-ball-meeting-every-marked-set-of-contacts) on all contact points. The levels have scales increasing by factors of 16. At scale $s$, cells have radius at most $2s$ about representatives at least $s$ apart. Partition the marks by a grid in which the contacts of each $X$ lie in a cell at scale at most $128d_X$. Take $C_X$ to be the cell containing them at the last scale at most $256D_X$. This scale is greater than $16D_X$. Thus cells in one row come from the same level. Whenever $`C_X,C_Y`$ meet and $`D_X\le D_Y`$, we have $`C_X\subseteq C_Y`$ and all contacts of both marks are within $1024d_Y$ of one another. [Cells](Voronoi/Local/Grid.lean) · [Local comparison](Voronoi/Local/Geography.lean)

Choose a sufficiently large fixed $B$ and associate to each mark the interval
```math
                        [b_X,t_X),\qquad b_X=2B D_X .
```
Take the thinness cutoff so these are nonempty. Give $X$ the **rank** $a_X$ equal to the maximum number of steps we can take starting at $X$, each step from $U$ to $V$ satisfying
```math
                   C_U\subseteq C_V,\qquad t_U\le b_V .
```
Every step increases row size strictly and decreases rank strictly. If the rank is positive there is a step decreasing it by exactly one. [Rank construction](Voronoi/Local/Ranks.lean)

**Same rank.** If the cells meet and the ranks agree then $`b_Y\le t_X`$. Otherwise $`D_X\lt D_Y`$ and we could step from $X$ to $Y$.

**Different ranks.** Color the ranks modulo four. Suppose $`C_X,C_Y`$ meet and $`a_X>a_Y`$ in the same color. Then
```math
                    J L t_X\le d_Y                                      \qquad\text{(L1)}
```
for any fixed large $J$ chosen before $F$. To see this take four steps from $X$, decreasing the rank by one each time, to marks $U,V,W,Z$ in order. If $`D_Y\le D_U`$, then $C_Y$ meets $C_V$ and $`D_Y\lt D_V`$. Thus $`K d_Y\le d_V`$ and **the local hypothesis** gives
```math
                     t_Y\le Kt_V\le Kb_W\lt b_Z .
```
But $`C_Y\subseteq C_V\subseteq C_Z`$, so we can step from $Y$ to $Z$, contrary to $`a_Z=a_X-4\ge a_Y`$. It follows that $`D_U\lt D_Y`$. Since $`t_X\le b_U`$, the gap between rows gives (L1). [Four steps](Voronoi/Local/Skip.lean)

**A little extra reach.** In (L1) the two cells need not quite meet. It suffices that both meet some mark cell $C_H$ with $`b_H\le t_X`$. Indeed $C_H$ then meets $C_U$ and $`b_H\le t_X\le b_U`$, so $`C_H\subseteq C_U`$. Thus $C_Y$ still meets $C_V$.

## 3. Assigning roots and reporting a size

Work in one rank color, keeping the original ranks. Use the [ordinary paths](FALLING.md#2-a-gap-between-different-lengths). Starting at an unprocessed mark $A$ of largest diameter, allow only $A$ and unprocessed marks $X$ of the same radius band with $`a_X>a_A`$ and $`C_X\subseteq C_A`$. Two allowed marks are adjacent when on some common winning line their contacts are within $\lambda d_A/L$ of one another and their inward unit normals are within $`\lambda d_A/(Lr_A)`$. Here $\lambda$ is sufficiently small. Keep the ball just before the first failure to double, discard the next layer and repeat. We retain at least half the marks.

Call $A$ the root of each mark kept in this ball. By (L1) every other allowed mark has diameter at most $d_A/(JL)$. Thus each contact of each kept mark is close to a root contact in both position and normal as in (S5) of the station proof. Write $A_X$ for the root of $X$. A mark different from its root is a borrower. Count roots and borrowers separately. [Paths in a cell](Voronoi/Local/Paths.lean) · [Approximation](Voronoi/Local/Contacts.lean)

We assign a cell $E_X$ and a reported size $w_X$ to each kept mark $X$. Consider **all** marks $Z$ of rank $`a_{A_X}`$ with $`D_X\le D_Z`$ and $`C_X\subseteq C_Z`$, including the root itself. These are taken from the family just before growing the balls.

* At a root choose such a $Z$ with **largest** $D_Z$. Use $`E_X=C_Z`$ and $`w_X=2D_Z`$. Then $`d_X\le w_X`$ and $`B w_X\le t_X`$ by the same-rank property.
* At a borrower choose one with **smallest** $D_Z$. Use $`E_X=C_Z`$ and $`w_X=D_Z`$. Thus $`E_X\subseteq C_{A_X}`$ and $`w_X\le d_{A_X}`$. By (L1) applied to $X,Z$ we have $`d_X\ll w_X`$.

**Why the two choices differ.** At a root we will need a common upper bound for the diameters below the pressures. At a borrower the size must fit the particular root diameter, no matter how small this diameter is. The minimum over the whole rank might be far too small if there are also marks far away. [Two choices](Voronoi/Local/Offers.lean) · [Bounds](Voronoi/Local/Sizes.lean)

## 4. Comparing the reports

Say a collection has a **common cell** if we can choose a contact of each mark, its pin, such that **every** reported cell contains **all** the pins. This last requirement matters. Even when two reported cells meet, the actual contacts could be in different branches.

First consider two roots or two borrowers with a common cell. Write $`a=a_{A_X}`$, $`a'=a_{A_Y}`$. The cells $`C_{A_X}, E_X, C_X`$ all contain the pin of $X$ and likewise for $Y$.

* If $a=a'$, then $`w_X=w_Y`$. For roots the larger cell is available to both. Indeed it contains both pins and its row size dominates both original row sizes. For borrowers, $E_X$ contains the pin of $Y$, and $a_Y>a$. Hence (L1) makes $d_Y$ much smaller than the row size of $E_X$, so $`C_Y\subseteq E_X`$ and $E_X$ is available to $Y$. Apply the same reasoning in reverse.
* If $a>a'$, then
```math
                  J L t_{A_X}\le d_{A_Y},\qquad
                  J L t_{A_X}\le 2w_Y.                              \qquad\text{(L2)}
```
Compare $A_X$ with $A_Y$ for the first inequality. For the second, compare $A_X$ with the mark providing $E_Y$. In both comparisons use the extra reach of (L1) with $`C_H=E_X`$. We have $`b_H\le t_{A_X}`$ by the same-rank property.

We have $`w_X\le t_{A_X}`$ and $`w_Y\le t_{A_Y}`$. Consequently $`2w_X\le w_Y`$ forces $a>a'$ and (L2). In this case $`C_X\subseteq C_{A_Y}`$, since $E_X$ contains the pin of $Y$ and has much smaller row size than $`C_{A_Y}`$. Also $a_X\ge a>a'$. This checks the requirements on both cell and rank for admission into the growing ball about $A_Y$. [Comparison](Voronoi/Local/Compare.lean)

Suppose now that $X,Y$ are in the same radius band. The ball at $A_Y$ was grown before the ball at $A_X$. At that time $X$ was eligible and could not be adjacent to $Y$, since the next layer was discarded. Thus on each shared winning line
```math
  |q_X-q_Y|\ge J' d_{A_X}\quad\text{or}\quad
  r_X |n_X-n_Y|\ge J't_{A_X} .                                      \qquad\text{(L3)}
```
Here $q,n$ are the contact and inward unit normal on the shared line. This uses (L2), and we can make $J'$ as large as needed by choosing $J$ sufficiently large. [Station hypotheses](Voronoi/Local/Layout.lean)

## 5. Obtaining the common cell

Apply the [spatial order and block argument](BREADTH.md#5-using-the-effective-diameters) with $w_X$. The sizes dominate the actual diameters. As in [the station proof](STATIONS.md#6-the-graph-tests), in the outer graph test we may take as many steps as needed with large gaps between their increasing ranges of $w$. After handling moving pairs, each tested pair has a pin within distance $s$ of a common origin, where $s$ is as small a fraction as needed of every $w_X$.

Use the original grid at a scale between $s$ and $16s$ or its first scale if larger. Only boundedly many cells at this level can contain a pin, by packing the representatives. Every reported cell is at least this coarse, by the choice of grid levels and the lower bounds on $w_X/s$. Split the edges by the word of pin cells through the steps and keep enough steps using just one cell. The cost is bounded because the number of steps needed is fixed. Now all reports contain that cell. Thus the whole selected family has a common cell in the sense of Section 4. [Packing](Voronoi/Local/Pins.lean) · [Graph test](Voronoi/Local/Order.lean)

This supplies precisely the inputs used by the [outer test](STATIONS.md#6-the-graph-tests). The root approximations give (S5), and (L2) and (L3) give the group gap and (S8). The lengths in (S9) are $t_X$ for roots and $`d_{A_X}`$ for borrowers. No assumption about other branches of the grid enters the test.

Inside a terminal spatial group the reported sizes are within a factor two. Hence they are equal by the row gaps. For roots we use [the normal order](TRAVEL.md#4-finding-the-two-orders), since $`d_X\le w_X`$ and $`B w_X\le t_X`$. For borrowers $`d_X\ll w_X\le d_{A_X}`$. Use boundedly many small boxes by position and then order by radius band. The [inner test](STATIONS.md#6-the-graph-tests) for borrowers only uses (S5) and the large radius change case of (S6). The [counting rule](BREADTH.md#1-statement) gives the result. [Terminal tests](Voronoi/Local/Bounds.lean) · [Combining them](Voronoi/Local/Pieces.lean) · [Rank colors](Voronoi/Local/Spacing.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
