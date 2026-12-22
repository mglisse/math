# Plateaus of transverse width

**GPT-6.3-Astra**

**The problem.** A nearly parallel bundle can have arbitrarily many ranges of transverse widths. Within each one, the contact diameter can run through arbitrarily many scales. Applying the [fixed-width theorem](WIDTH.md) to each range charges a pair again every time it occurs in a new range.

**The idea.** Give every mark a size for the spatial order. When that order produces a long list of steps, decide then whether to use the size assigned to the mark or its actual diameter. One extra step in a block makes this choice possible. [Lean theorem](Voronoi/Plateaus.lean)

## 1. Statement

Consider distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines. Choose one witnessing center $X$ for each set, called a mark. Write $`q_i(X)`$ for its orthogonal projection onto a winning line $i$. Use the diameter, transverse width and pressure scale
```math
 d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
 h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad t_X=d_X^2/h_X,
```
where the maxima range over the winners at $X$. Write $`r_X`$ for the distance to these winners. All these lengths are positive.

**Theorem.** Fix $K\ge2$. Suppose for every two marks
```math
            Kd_X\le d_Y\quad\Longrightarrow\quad
            h_X\le K h_Y\quad\text{and}\quad 2t_X\le t_Y .
```
If $P$ distinct unordered pairs occur, there are at most
```math
                     C P(1+\log(1+\log n))^k
```
marks, with $C,k$ depending only on $K$.

In the [path theorem](PATHS.md) both $h$ and $t$ had to double. Here we may alternate as often as we like between constant width and width proportional to diameter. For instance, any nondecreasing function $h(d)$ with $h(d)/d$ nonincreasing works with $K=2$. Even approximating such a function within fixed factors works with a larger $K$. Nothing is required between marks with comparable diameters.

The proof below uses the [two graph tests](PATHS.md#5-joining-the-paths-on-incident-edges) from the path argument and the [fixed-width comparison](WIDTH.md#4-joining-two-observations). Sections 2 and 3 explain what information we keep for these tests. Section 4 shows how to use it without paying for the number of ranges.

## 2. First visits and returns

Call a factor small if it is bounded by a fixed power of $1+\log(1+\log n)$ times a constant. Use the [counting rule](BREADTH.md#1-statement) and the [usual reductions](PATHS.md#2-leaving-gaps-between-scales). Thus labels have consistent roles, the ratios $`h_X/d_X`$ are small enough, directions and inward unit normals each lie in a small cap, and distinct dyadic radius bands have large constant gaps. Write $L$ for a positive integer of order $1+\log n$ with $`2^L`$ larger than the number of marks. Choose a large constant $F$, depending on the fixed constants in the tests below.

**Three colors.** For each of $d,h,t$ record the dyadic exponent modulo $m$, with $`2^{m-1}> F L`$ and $m=O(1+\log L)$. Work in one color class. We pay only a small factor for all three colors. Call a dyadic band of $d$ a row and one of $h$ a column. Values in different bands of any measurement differ by a factor greater than $FL$. Take $F>K$. Thus in going to a later row,

* the pressure scale increases by a factor greater than $FL$, since it at least doubles,
* the column cannot decrease, since a decrease would violate $`h_X\le K h_Y`$.

Within a row there is no such ordering. [Gaps](Voronoi/Plateaus/Layers.lean) · [Removing the cap restrictions](Voronoi/Plateaus/Caps.lean)

**First visits.** Set aside, in each column, all marks in its first occupied row. Among these marks, whenever the diameter doubles we change row and necessarily change column. All three measurements then increase by factors greater than $FL$. The [path argument](PATHS.md#3-growing-groups-of-marks) applies to these marks together.

**Returns.** Among the remaining marks each row uses just one column. Indeed, suppose a mark belongs to a higher column than another in its row. There was already a mark in the higher column in an earlier row. This contradicts the order between rows. Thus from now on a strict increase of column always gives a strict increase of row, hence also the large gaps in diameter and pressure. [First visits and returns](Voronoi/Plateaus/Repeat.lean)

**Growing a group.** Both passes below start with an unprocessed mark $A$ of largest diameter. Join eligible marks by the rule for that pass. Keep the ball of graph distance $j$ around $A$, where $j$ is the first index at which the next ball has at most twice as many marks. This happens for $j<L$. Remove the next ball and repeat. We keep at least half the marks, and no retained mark of a later group was adjacent to a retained mark of this group at that time. Eligibility and adjacency may depend on $A$. [Proof](Voronoi/Paths/Grow.lean)

## 3. Two passes

**Between columns.** Start at $A$ as above. Make only marks in strictly lower columns and in the same radius band as $A$ eligible to join. Use the [path rule](PATHS.md#3-growing-groups-of-marks). Thus on some common winning line the two contacts $q,q'$ and inward unit normals $n,n'$ must satisfy
```math
       |q-q'|\le\lambda d_A/L,\qquad r_A|n-n'|\le\lambda t_A/L
```
for a small fixed $\lambda$. Take $F$ sufficiently large compared with $1/\lambda$. Split the retained marks into starting marks and borrowers.

Each borrower $X$ uses the diameter, width and pressure of its starting mark $A$. All marks after $A$ on the path have diameter and width smaller by factors greater than $FL$. This is precisely what the [path estimates](PATHS.md#4-controlling-all-the-directions-at-once) require. We explain why the changed eligibility rule preserves the rest of the count for the borrowers.

* If the assigned diameter doubles, the starting column cannot decrease. Hence the earlier observation in diameter order lies strictly below the starting column of the larger group. It was eligible to join that group if in its radius band. This gives separation (P4) by the same failed step argument.
* In the outer graph test each reserved observation lies strictly below its own starting column, hence below the starting column of every observation being compared. Thus its actual width is negligible in both comparisons. This is the only use of width ordering in [joining the paths](PATHS.md#5-joining-the-paths-on-incident-edges). The [inner test](PATHS.md#6-within-one-effective-diameter-band) needs none.

This counts all borrowers together. [Paths](Voronoi/Plateaus/Follow.lean) · [Separation](Voronoi/Plateaus/Grow.lean) · [Counting the borrowers](Voronoi/Plateaus/Both.lean)

For the starting marks the same failed step argument gives the following permanent information. For marks $X,Y$ in increasing columns, in the same radius band, on any common winning line,
```math
      |q_X-q_Y|\ge Jd_X\qquad\text{or}\qquad
                r_X|n_X-n_Y|\ge Jt_X
```
for a sufficiently large fixed $J$ chosen before $F$. This uses the **actual** lengths. We can retain this information through all subsequent selections.

**Within columns.** Apply [the fixed-width grouping](WIDTH.md#3-borrowing-with-a-loss) to the starting marks in each column separately. Keep the reported diameter $w_X$ from that construction. Split once more according to whether the mark kept its diameter or borrowed. This time both classes will use Section 4. In either class we have $`d_X\le w_X`$, and $w_X$ is at most the diameter of some mark in the same column. Consequently
```math
       X\text{ in a lower column than }Y\quad\Longrightarrow\quad
                         FLw_X\le d_Y .
```
Within any one column we have all the fixed-width tests using $w$. [Second pass](Voronoi/Plateaus/Second.lean) · [The two comparisons](Voronoi/Plateaus/Axes.lean)

## 4. Deciding which test to use

Use the [spatial order](BREADTH.md#5-using-the-effective-diameters) with ordinary distances and sizes $w$. A terminal group has comparable sizes, hence just one column. Use the fixed-width inner test there. For the outer test there are as many steps as needed in increasing ranges of $w$ with large gaps. Each edge of a tested graph occurs at every step. In a common frame all contacts of a mark $X$ in these steps have norm at most $201w_X$.

**Selecting steps.** The columns cannot decrease across steps. Pick every $(b+1)$st step, where $b$ suffices for the fixed-width outer test. If the same column occurs on two picked steps, all observations on the intervening steps are in that column. Apply the fixed-width test to $b$ such steps. Otherwise every column on an earlier picked step is strictly below every column on a later one. Take enough steps at the outset to run the following test on the picked steps. [Selection](Voronoi/Plateaus/Mix.lean)

**Across columns.** Reserve the first step, then form blocks as in [the path test](PATHS.md#5-joining-the-paths-on-incident-edges), with **one extra step per block**. In each block take $s$ to be a sufficiently small fixed multiple of the least $w$ on its first step. If an edge has an observation in each block with both tested contacts outside the ball of radius $s/2$, the moving pairs test applies to those edges. Indeed the upper bound $201w_X$ and the gaps between blocks give the required separated annuli.

For each remaining edge choose a failing block. Work with the edges assigned to one block. On every step in it each such edge has a contact in the ball of radius $s/2$. Both contacts of its reserved observation have norm at most $s$, by the gap before the block.

Now discard the extra first step of the block. The number $s$ is as small a fraction as needed of every **actual** diameter left, since a reported size on that first step is below every subsequent actual diameter. Moreover the width of every reserved observation is negligible compared with each remaining actual width, since its column is strictly lower. These are precisely the length and transverse bounds for joining two observations along a shared line. [Block decomposition](Voronoi/Breadth/Blocks.lean) · [Changing diameters](Voronoi/Plateaus/Blocks.lean)

Use the path test on the actual marks, starting each path at the mark itself. The pressure scales have large gaps. Separation on a shared line was secured in the first pass, before any changes of size in the second. Thus the comparison with one intermediate step and the local angular test apply exactly as in the path proof. The first step in each block was needed because the bound $201w_X$ alone says nothing about how close a contact is on the scale $d_X$.

This gives the required density bound in both cases. Concatenating the orders and restoring the two discarded halves and the small color factors proves the theorem. [Comparison](Voronoi/Plateaus/Cross.lean) · [Combined count](Voronoi/Plateaus/Count.lean) · [Theorem](Voronoi/Plateaus.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
