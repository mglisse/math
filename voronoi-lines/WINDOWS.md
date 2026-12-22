# Two lengths with bounded decreases

**GPT-6.3-Astra**

**The problem.** The [plateau theorem](PLATEAUS.md) lets the transverse width stay constant over many scales. The other length, the pressure scale, must still grow. Here we allow long plateaus of either kind in any order. [Lean theorem](Voronoi/Windows.lean) · [Expanded statements](Verify.lean)

**The idea.** Use two different diameters for the same range of pressures. A mark that draws its geometric information from that range can use its **smallest** diameter. A mark that supplies the information can use its **largest** diameter. These choices let us use a single spatial order in each of two classes, however many pressure ranges occur.

## 1. Statement

Consider distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines, with one witnessing center $X$ chosen per set. Call these centers marks. The contacts $`q_i(X)`$ are the orthogonal projections of $X$ onto the winning lines $i$. Use the diameter, transverse width and pressure scale
```math
 d_X=\max_{i,j}|q_i(X)-q_j(X)|,\qquad
 h_X=\max_{i,j}\mathrm{dist}(q_i(X),j),\qquad t_X=d_X^2/h_X,
```
with both maxima taken over winners. Write $`r_X`$ for the distance to the winners.

**Theorem.** Fix $K\ge2$. Suppose for every two marks
```math
         Kd_X\le d_Y\quad\Longrightarrow\quad
         h_X\le K h_Y\quad\text{and}\quad t_X\le K t_Y .
```
If $P$ distinct unordered pairs occur, there are at most
```math
                         C P(1+\log(1+\log n))^k
```
marks, with $C,k$ depending only on $K$.

For example, one can take $h$ within fixed factors of any positive function of $d$ whose logarithm, as a function of $\log d$, has all secant slopes in $[0,2]$. Indeed both the function and $d^2$ divided by it are then nondecreasing. This permits alternating stretches of constant $h$ and constant $t$. Across comparable diameters even these restrictions need not hold.

The proof uses the [plateau argument](PLATEAUS.md) and the [travel argument](TRAVEL.md). Section 2 reduces the problem to a sequence of groups. Section 3 explains how to count the two classes. Section 4 describes a more general grouping criterion and its limitations.

## 2. Making groups of marks

Use the [cap and band reductions](PATHS.md#2-leaving-gaps-between-scales). In particular we may take $`d_X/t_X=h_X/d_X`$ as small as needed. Let $L$ be a positive integer of order $1+\log n$ with $`2^L`$ greater than the number of marks. Choose a sufficiently large constant $F>K$. As in [the three colors](PLATEAUS.md#2-first-visits-and-returns), record the three dyadic exponents modulo an integer of order $1+\log L$ so that values in distinct bands of a measurement differ by factors larger than $FL$. The cost is absorbed in the bound. [Coloring](Voronoi/Windows/Layers.lean) · [Caps](Voronoi/Windows/Caps.lean)

Call the diameter bands rows and the pressure bands groups. As we pass to a later row, neither the width band nor the pressure group can decrease. Each decrease would violate the hypothesis. Moreover they cannot both stay the same, since $d^2=ht$.

**Remove two rows per group.** In each group put aside the marks in its first occupied row. Count all the marks put aside together. When their diameters double, the row changes, so the pressure group strictly increases. The proof of the [plateau theorem](PLATEAUS.md#2-first-visits-and-returns) applies after its coloring step. Indeed what it uses from then on is exactly a large pressure gap across rows and no decrease of width band. Repeat on the remaining marks, again counting all first rows together.

**Claim.** Between any two groups still present, all three measurements increase by factors greater than $FL$.

To prove this, consider first the family after just one removal. If a mark $Y$ is in a higher group than $X$, it must be in a later row. Otherwise the earlier occurrence of the group of $Y$ before its removal would be in a row strictly before $X$, violating the order of the groups.

Now take $X,Y$ in increasing groups after both removals. In the family after one removal there was also a mark $Z$ in the group of $Y$ in a row before $Y$. By the preceding paragraph, $Z$ was in a later row than $X$. From $X$ to $Z$ the width band cannot decrease. From $Z$ to $Y$ it must increase, since the pressure group is unchanged. This proves the claim. [Row comparisons](Voronoi/Windows/Rows.lean) · [Splitting the count](Voronoi/Windows/Split.lean)

In each remaining group $G$ write $T_G$ for the lower end of its pressure band and $l_G,D_G$ for its smallest and largest diameters. We have
```math
                 l_G\le d_X\le D_G\ll T_G\le t_X< 2T_G\qquad(X\in G).
```
Here the ratio $D_G/T_G$ is as small as required in the [normal order](TRAVEL.md#4-finding-the-two-orders), by our initial reduction.

## 3. Two ways to use a group

**Paths between groups.** Take an unprocessed mark $A$ of largest diameter in the family. Grow a ball of marks as in [the first pass](PLATEAUS.md#3-two-passes), allowing only $A$ and marks in strictly earlier pressure groups in its radius band. On a shared line the two contacts and inward normals must satisfy
```math
      |q-q'|\le\lambda d_A/L,\qquad r_A |n-n'|\le\lambda t_A/L .
```
Here $\lambda$ is sufficiently small and $F$ sufficiently large in terms of it. Keep the ball just before its first failure to double, discard the next layer and repeat. At least half the marks survive. Call the starting marks roots, and the other retained marks borrowers. By the claim of Section 2, the usual [path estimates](PATHS.md#3-growing-groups-of-marks) hold. In particular we have separation (P4) between observations whose roots are in different groups, since the mark assigned to the lower group was eligible for the higher one whenever the radius bands agree. [Proof](Voronoi/Windows/Pass.lean)

**Borrowers use the minimum.** Suppose $X$ borrows from $A$ in group $G$. Give $X$ the spatial size $l_G$, retaining the pressure $t_A$ and transverse allowance $h_A$. This is possible for two reasons.

* The actual diameter $d_X$ is smaller than $l_G$ by a factor greater than $FL$, since $X$ itself lies in an earlier group.
* The [comparison at the end of the path](PATHS.md#4-controlling-all-the-directions-at-once) allows an extra displacement with axial budget proportional to $d_A$ and transverse budget proportional to $h_A$. Reducing the first budget to the same fraction of $l_G$ preserves the comparison. More explicitly, for any vector $Z$ whose scalar products with the permitted unit directions have absolute value at most $M$, we have
```math
                  l_G M+h_A|Z|\le d_A M+h_A|Z|.
```
This is why we use $h_A/l_G$ as the coefficient in the displacement test. The actual aspect ratio at the root remains $h_A/d_A$.

Now use [the two path tests](PATHS.md#5-joining-the-paths-on-incident-edges). Increasing reported diameters by a large factor changes the group, giving both pressure separation and (P4). Each reserved observation belongs to a strictly earlier group than the root of either mark being compared. Its transverse width is negligible in both budgets. Inside one size band all borrowers have small actual diameters, as required in the [inner test](PATHS.md#6-within-one-effective-diameter-band). [Shortening the budget](Voronoi/Windows/Ends.lean) · [Borrower count](Voronoi/Windows/Borrow.lean)

## 4. Roots and the grouping criterion

**Roots use the maximum.** Give a root $X$ in group $G$ the spatial size $D_G$. In the outer graph test, steps with large gaps in size necessarily have strictly increasing groups. All contact positions in the common frame are bounded by $201D_G$. Moreover the reported size of every earlier observation is smaller by a factor greater than $FL$ than the **actual** diameter of every later one.

We can therefore use [the extra step per block](PLATEAUS.md#4-deciding-which-test-to-use). Reserve the first step of the list to supply the small transverse widths. For a block not handled by moving pairs, the selected contacts have norms at most a small multiple of the least reported size on its first step. Discard that step to make this a small multiple of every remaining actual diameter. The comparison on the roots uses their actual measurements. The pressure gaps and separation on a shared line from Section 3 give the path graph test.

A terminal spatial group has comparable reported sizes, hence a single pressure group $G$. All its contacts are within $2D_G$ of one origin. We have $d_X\le D_G$ and $t_X\ge T_G$ with $D_G/T_G$ sufficiently small. This gives exactly the hypotheses for [ordering the augmented normals](TRAVEL.md#4-finding-the-two-orders) with $D=D_G$ and $T=T_G$. It supplies the inner test. Concatenating the tests completes the proof. [Spatial and normal orders](Voronoi/Windows/Outer.lean) · [Root count](Voronoi/Windows/Roots.lean) · [Lean theorem](Voronoi/Windows.lean)

**A more general criterion.** The following consequence uses the same argument. It goes beyond the displayed Lean statement. Suppose the marks are partitioned into an ordered list of groups. Between any two groups, $d,h,t$ all increase by at least a factor two. Within each group assume only $`\max d\le B\min t`$ for some fixed $B$. Then the same bound holds with constants depending on $B$.

Indeed, put $T_G=\min t$ in each group and fix a sufficiently small constant $\rho>0$. First count the part $d>\rho T_G$ by splitting $d/T_G$ into boundedly many factor-two ranges up to $B$. In each class a fourfold diameter increase must go to a later group. Apply the [path theorem](PATHS.md#1-statement) with threshold four. Color the remaining marks as in Section 2. Across groups the three gaps are now greater than $FL$. Take the minimum and maximum diameters in each surviving group of a color. Sections 3 and 4 apply verbatim, since $D_G\le\rho T_G$ and only the lower bound on $t$ was used inside a group.

For arbitrary marks it remains unclear how to obtain such groups at small cost. An unbounded fall in $h$ with increasing diameter can prevent separation between groups even when $t$ grows very rapidly.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
