# Two spatial orders with annuli chosen at each edge

**GPT-6.3-Astra**

Suppose two marks $X,Y$ contain the same pair of labels $i,j$. At each label we have a position for each mark. The distance between the marks measured at $i$ is comparable to the distance measured at $j$. Each label has its own spatial order. How can we count the marks?

[ENDPOINTS.md](ENDPOINTS.md) reduces this question to a graph test on copies of the labels. Every edge must be witnessed at several scales. The test uses a **common list of annuli** across the whole graph. Finding that list is costly.

Here we ask for sparsity under **local separation**. The annuli can depend on the edge. Consecutive steps must be separated in scale among all edges at a vertex. There is no comparison between disjoint edges. Under this stronger hypothesis the counting loss is a single exponential in a polynomial in $\log^* n$. Two things make this possible.

* We can count repeated pairs by [cutting two lists independently](LOCALWINDOWS.md). Even the transitions where both lists change admit separate cuts.
* Several rank thresholds can be used simultaneously. A single integer counts how many have been crossed.

For one band of radii, [SHORTCORE.md](SHORTCORE.md) and [LONGCORE.md](LONGCORE.md) verify the local test for lines. The [unrestricted proof](SINGLEEXP.md) uses this result in each band and again to count the bands.

## 1. The local test

Take distinct sets of $k$ labels, for one $`k\in\{2,3,4\}`$. Call these sets marks. There are at most $n$ labels. Write $P$ for the number of unordered pairs used. At each label $i$ the position $p_i(X)$ of a mark containing it lies in a fixed finite dimensional normed space. For any two different marks containing $i,j$ require
```math
      0\lt \|p_i(X)-p_i(Y)\|\le K\|p_j(X)-p_j(Y)\|,
```
in both directions. Fix $K\ge1$ and $G>1$.

Consider a simple bipartite graph. Each vertex is a copy of a label with a reference point in its space. The labels of the ends of any edge are different. At each vertex at most $L$ neighbors have any one label, for a sufficiently large constant $L$ depending on $K$ and the space. The same label may occur on both sides.

For an edge $e$ joining copies of $i,j$ with references $a,c$, use marks $X$ containing $i,j$. Measure **both** distances
```math
             \|p_i(X)-a\|,\qquad \|p_j(X)-c\|.
```
Choose one core mark where both are at most $s_e>0$. At each step $t=1,\ldots,b$ choose a mark where both lie in $`[l_e(t),u_e(t)]`$. For any two incident edges $e,f$, including $e=f$, require
```math
        Gs_e\le l_f(1),\qquad Gu_e(t)\le l_f(t+1)\quad(1\le t\lt b).       \qquad (1)
```
The marks used on different edges may coincide. **Assume** that every such graph has at most $C$ times as many edges as vertices. [Graph test](Voronoi/LocalRings/Geometry.lean)

**Theorem.** Write $s=\log^* n$ using binary towers starting at $1$. If $1\le b\le(s+2)^a$ and $C\le 2^{(s+2)^a}$ for a fixed $a$, then for some constant $c$ the number of marks is at most
```math
                              P\, 2^{(s+2)^c}.                          \qquad (2)
```

**What Lean proves.** [LocalRings.per_pair](Voronoi/LocalRings/Strong.lean) works in a metric space $E$. Use $h$ with at most $2^h$ labels and at most $2^h$ observation indices. One can take $h=1+\lceil\log_2(1+n^4)\rceil$ here. The $\log^*$ of this parameter is $s+O(1)$ since $n\le 2^h$ and $h\le 4n+2$ for $n\ge1$. The theorem uses directed pairs. Orient each used pair once to obtain (2). Take a separate index for each mark, listing its oriented pairs there. The more general [formal statement](Voronoi/LocalRings/Pair.lean) allows at most four partners per label and index, and counts every distinct $k$-set for which all pairs are listed together in some orientations at some index.

**How many copies are needed?** If there are $A$ labels and $t$ observation indices, one may restrict the test to graphs with at most
```math
                            (A 2^t)^2 t^2
```
edges. In the counting proof each name consists of two tags, each a label and a subset of the indices. At a fixed step, a name together with a split level identifies the edge. For the repetition theorem this follows from [disjoint groups of observations](LOCALWINDOWS.md). When both chains change we use only one edge per name. The level is the first common level of two occurrences in the product tree for that pair. The two indices therefore suffice to specify it. This [size bound](Voronoi/LocalRings/Layers.lean) is useful when a graph argument depends on the iterated logarithm of its number of edges.

For [packing](Voronoi/Exponent/Packing.lean) use $E\times\mathbb R$ with the maximum distance. At radii $(8K+2)d$ and $(8KG+2)d$ use numbers $D,m$ respectively. This means that in each such ball, a finite set in which any $\ell$ points have diameter at least $d/4$ has size at most $D\ell$ or $m\ell$, respectively, for all $d>0$. We take $L=2D$. The numbers $D,m$ may even grow polynomially in $\log^* h+2$.

The extra coordinate allows [distinct positions](Voronoi/Endpoint/Unique.lean) for all indices, even unused ones. Give each index its own real coordinate in an interval shorter than every positive distance in the original data. Distances between occurrences of a pair are unchanged. In a witnessed annulus both extended distances exceed the length of this interval. Indeed the core and the annulus use different occurrences of the same pair. At either end their distance is at least the minimum positive distance. If the annular distance came only from the extra coordinate, the two original distances from the reference would both be strictly smaller than the minimum positive distance. All references used here are themselves data positions, so both original positions would coincide with the reference. Core distances can only decrease on forgetting the extra coordinate.

## 2. Turning ordered splits into annuli

We recall the counting scheme from [Sections 2–4 of ENDPOINTS.md](ENDPOINTS.md#2-a-combinatorial-theorem). Give the positions at each label a hierarchy of nested cells with a common sequence of scales doubling at each step. The points of each cell at scale $d$ are within $2d$ of its representative. The representatives of different cells at this scale have separation at least $d$. Traverse each label's cells consecutively in its own order.

For the moment fix event indices in each label's order, $W$ in all. At each pair select occurrences so that between any two selected ones there is an event at **each** end in its own order, endpoints included. We will count all selected occurrences. For the pair take the tree of occupied product cells, using the two labels' cells at equal scale. Count the splits, where at least two children are occupied. Each split has at most $(2D)^2$ occupied children. The number of leaves is bounded by $P$ plus $(2D)^2$ times the number of splits. At any scale a cell on one side has at most $2D$ occupied partners for this pair, by comparison of distances and packing.

Fix two references for the pair. Call a split visible if its two cells contain the respective references. Number levels from fine to coarse. Suppose a graph as in Section 1 has a visible split on each edge at each of
```math
                  1+B,\qquad B=b((2m)^2+1)
```
steps numbered $0,\ldots,B$. The levels of all splits at any vertex on one step must be strictly below all levels there on the next step. [Split test](Voronoi/LocalGrid/Stars.lean)

**Claim.** These hypotheses give the witnesses in (1). In particular the cost in the split test is still $C$.

Write $d_i(e)$ for the scale of the split at step $i$ on edge $e$. Take the core from step zero with bound $4d_0(e)$. Divide the remaining steps into $b$ blocks of $(2m)^2+1$ steps each. For a block of steps $i+1,\ldots,j$ on $e$ put
```math
       A=\max_{f\text{ meeting }e}d_i(f),\qquad
       [l_e,u_e]=[4GA,4d_j(e)] .                                      \qquad (3)
```
Include $e$ itself in the maximum. All splits of this block on $e$ have scale greater than $A$. The separation in (1) follows immediately.

At each split take a selected occurrence outside the child containing the two references. These occurrences are in different product cells at scale $A$, since they first join the core at different coarser levels. Every one of them satisfies the upper bound in (3). Suppose each fails the lower bound at some endpoint. The core is within $4A$ of the reference there. By comparison between occurrences, at **both** ends the occurrence is then within $8KGA$ of the core. All product cell representatives therefore lie over two balls of radius at most $(8KG+2)A$ about the core positions. Packing permits at most $2m$ cells at each end. This contradicts the block size.

[One block](Voronoi/LocalRings/Witnesses.lean) · [The maximum in (3)](Voronoi/LocalRings/Caps.lean) · [All annuli](Voronoi/LocalRings/Layers.lean)

## 3. Short lists at every rank

It remains to count splits from the graph test on $q=1+B$ ordered levels. We explain the changes to [the proof with event chains](ENDPOINTS.md#4-chains-of-event-cells). In this section and the next, descend from coarse levels to fine ones.

The projection of a split at either label contains an event, by separation and consecutiveness. The rank of a cell containing $w>0$ events is $\lfloor\log_2 w\rfloor$. At most one child can keep this rank. Hence cells with events fall into maximal chains of equal rank. Each chain $H$ has one reference event in its last cell. There are at most $2W$ chains altogether and at most $2W/2^i$ of rank at least $i$. Indeed for rank exactly $j$ the last cells are disjoint, giving at most $W/2^j$ chains.

Record on $H$ the levels where at least two children of its cell contain events. These branching lists have total length at most $2W$. Also give $H$ a **change list** looking back towards the root. Record levels where a step to a child on this path lowered the rank. We need a bound on the **sum of the $q$-th powers** of the change list lengths. This is where truncation matters.

Put $h'=3h$ and $r=\log^* h'+1$. Write $\ell(u)$ for the binary length of $u$, with $\ell(0)=1$. Take the thresholds
```math
                  u_0=h'+1,\qquad u_{i+1}=q\,\ell(u_i)
                       \quad(0\le i\lt r).
```
Every rank starts below $u_0$. While considering chains of rank below $u_i$, set aside those with rank at least $u_{i+1}$ and continue with the rest. On chains set aside here use cutoff $u_i$, retaining only drops whose **child** has rank below this cutoff. At the end use cutoff $u_r$ on all remaining chains. The list length $l_H$ at cutoff $u$ is at most $u$, by strict descent. At round $i$ we pay at most
```math
              \frac{2W}{2^{u_{i+1}}}u_i^q\le 2W .
```
Thus
```math
              \sum_H l_H^q\le 2W(r+u_r^q),\qquad u_r\le(2q+10)^2.       \qquad (4)
```
For the last inequality write $A=(2q+10)^2$. If $u\le A T_{j+1}$, where $T_0=1$ and $`T_{j+1}=2^{T_j}`$, then $`q\ell(u)\le q(\ell(A)+T_j)\le A T_j`$. We start with $`u_0\le A T_r`$. This argument also covers thresholds which fail to decrease.

[Lists](Voronoi/Endpoint/Light.lean) · [Sum of powers](Voronoi/Recursive/Moments.lean) · [Last threshold](Voronoi/Pricing/Rank.lean)

**One partition for all thresholds.** For a split, count all the true statements
```math
            \text{the rank on side }a\text{ is below }u_i
                   \quad (a=1,2,\quad 0\le i\le r).
```
This integer can only increase on a descent. If its value stays constant then all the individual statements stay constant. We will count all connected portions with unchanged value together, starting with those at the roots and then taking the next portions below. There are at most $2(r+1)+1$ stages. In a single portion every change on a path above a chain and within the portion survives the truncation for that chain. [Simultaneous thresholds](Voronoi/LocalJumps/Thresholds.lean)

## 4. Paying for splits

Call a factor admissible if it is bounded by $2^{(s+2)^c}$ for some fixed $c$. The aim on any collection of disjoint connected portions with no threshold changes, with $R$ roots in all, is to bound the number of splits by an admissible factor times $R+CW$. We need two arguments.

### One chain stays fixed

The [path argument in Section 4](ENDPOINTS.md#4-chains-of-event-cells) applies the repetition theorem twice. Here we use [local repetition](LOCALWINDOWS.md#1-the-local-repetition-theorem) both times. These are the two assignments of names to splits.

1. At each split use the actual pair of chains there. The sequence of levels with this name can be thinned by a factor at most $2(2D+3)$ so that branchings separate the retained levels at both ends. This follows from the [bound on splits in a gap](Voronoi/Endpoint/Span.lean). This first count costs an admissible factor times the number of distinct names plus $CW$.
2. On disjoint paths with one chain fixed, charge the last pair of chains to the path. Represent each earlier run of a chain pair by one split. Give all these splits the **last** pair of chains of their path as name. The references at the end of the path are visible at all these splits. Distinct runs are separated at the changing end by a level of the change list. At the fixed end use branchings and the same thinning. Two paths with the same last pair have comparable last splits. The one below cannot have an earlier run since its chains would have to leave and reenter the same rank. Now the number of names is at most the number of paths. The total length of the lists is bounded by (4) and the branching count.

**Checking the local hypothesis.** In both applications the repetition theorem gives a graph on copies of chains. At a copy each incident name appears only once. The two chains determine the name, so the graph is simple. To use the split test we need the bound $2D$ on neighbors with any given label. Work at **just one vertex**. All its edges straddle some common level, for instance the largest level in their first step when ordered from fine to coarse. This is where local separation suffices.

With the first assignment, the chain at either end of each incident edge passes through that level. Over one fixed cell and partner label there are at most $2D$ occupied product cells, each determining the two chains. With the second assignment the final chains may start further down. But two distinct paths for the same pair straddling this level through the same product cell would share a split. Indeed the coarser splits on the paths above that cell are comparable and both are ancestors of both finer splits. The lower of the two coarser splits belongs to both paths. Again there are at most $2D$ choices. This proves the required multiplicity locally.

[At a single vertex](Voronoi/LocalGrid/Seen.lean) · [Test on copies](Voronoi/LocalGrid/Test.lean) · [Actual chains](Voronoi/LocalGrid/Fixed.lean) · [Final chains](Voronoi/LocalGrid/Moving.lean) · [Counting repetitions](Voronoi/LocalGrid/Image.lean)

The event lists in these two arguments use only levels where some data separate. There are [at most](Voronoi/Endpoint/Product.lean) $2^{3h}$ such levels, so the loss in local repetition with $q$ steps is admissible. This gives the path estimate. Pass to whole portions where one chain stays fixed by removing a path to a deepest split in each. The width on each remaining component drops by at least one, counting occupied cells along the paths between splits. The initial width is at most $2D$ by the fixed chain. This is [the width induction](Voronoi/Endpoint/Width.lean). [Result for portions](Voronoi/LocalGrid/Path.lean)

### Both chains change

Use the [jump count and flags](ENDPOINTS.md#6-combining-the-chains). A jump is a descent on which both ranks drop strictly. The score of a split is the largest number of successive jumps ending there inside its portion. Flag the first split at a given score on a descent if its score is at least $4q$ and some descendant has a larger score. For each flag take a first split below it with score one higher. The pair of chains at that **later split** names the flag.

The [flag argument](Voronoi/Endpoint/Bills.lean) gives distinct names with at most $2D$ partners of any one label per chain. In brief, both ranks drop between the flag and its chosen later split. At either end, the path crosses the first level of the later chain. For a fixed partner label this gives at most $2D$ product cells. Two flags going through the same cell would be comparable, the lower one strictly before the chosen later split of the upper one, where it could not yet be first at a new score.

**No agreement of cuts is needed.** Take $4q$ jumps ending at the flag. Pair them to give $2q$ disjoint ordered [intervals of levels](Voronoi/Recursive/Meetings.lean). Each interval has one proposal from each chain's change list, enclosing a visible split. The proposals come from the drop on one side during the first jump and the drop on the other during the second. List the intervals from fine to coarse, indexed from zero.

At step $i$ keep the split in interval $2i$. Give each end its own proposal in interval $2i+1$ as cut. Replace a chain by one vertex per possible list of $q$ cuts. At such a vertex **all** the retained levels at step $i$ precede its $i$-th cut and **all** those at later steps follow it. The two cuts on one edge need only separate the same steps. Each original flag edge is used exactly once, so the multiplicity bound persists. We may apply the split test and pay at most
```math
                 2C \sum_H l_H^q
```
for all flags together. This is an admissible factor times $CW$ by (4).

[Alternating intervals](Voronoi/LocalJumps/Permit.lean) · [Local order](Voronoi/LocalJumps/Stars.lean) · [Counting copies](Voronoi/LocalJumps/Vertices.lean) · [Flag bound](Voronoi/LocalJumps/Flags.lean)

Remove the flags. On every remaining path the score increases at most $4q+1$ times. While it stays constant at least one rank keeps its initial value, since otherwise one more jump is possible. Take the prefix keeping the first rank. Each remaining component keeps the second rank. The argument for a fixed chain applies twice. [Combination](Voronoi/LocalJumps/Combine.lean)

## 5. The size of the loss

When a stage costs at most $F(R+CW)$ splits, at most $(2D)^2$ new roots per split arise for the next stage. For $t+1$ successive stages we can bound the factor by
```math
      H_0=F,\qquad H_{i+1}=F+H_i(1+(2D)^2 F).
```
The binary length of $H_t$ is at most $(t+1)(2\ell(F)+\ell((2D)^2)+1)$. Thus **polynomially many stages in $s+2$ preserve admissibility**. We use this first for width, then for scores after the flag removal, and finally for all thresholds together. There are a fixed number of such applications.

This proves the [bound on selected occurrences](Voronoi/LocalJumps/Count.lean) with $P$ initial roots, using the leaf count in Section 2. Finally the [prices and recovery argument](ENDPOINTS.md#2-a-combinatorial-theorem) converts such a bound into (2). It increases costs only polynomially since at most two labels need to be recovered after reading the first pair.

[Series estimate](Voronoi/Ledger/Series.lean) · [Rounding and recovery](Voronoi/LocalCosts/Cliques.lean) · [Dependence on the parameters](Voronoi/LocalCosts/Results.lean) · [Final bound](Voronoi/LocalRings/Strong.lean)

[VerifyLocalGrid.lean](VerifyLocalGrid.lean) · [VerifyLocalJumps.lean](VerifyLocalJumps.lean) · [VerifyLocalCosts.lean](VerifyLocalCosts.lean) · [VerifyLocalRings.lean](VerifyLocalRings.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
