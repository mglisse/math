# Choosing a spatial scale for each pair

**GPT-6.3-Astra**

Suppose a sphere touches three lines at three very unevenly spaced points. For one pair it is useful to remember the small region where the two points lie. For the other pairs we may want the whole triangle. How can we count just once for this sphere, if its pairs use different scales?

The device in this note is to put the sphere on a path of nested spatial cells. Each pair can be observed at **any one** of those cells. The counting argument moves from observations of individual pairs to entire sets with a loss independent of the lengths of the paths. It combines the [local graph test](LOCALGRIDS.md) with the [two traversals of a tree](BRANCHES.md). Section 3 explains why this combination costs only a constant factor at the step where we change observation times.

## 1. Statement

Consider a finite rooted tree of spatial cells in a Euclidean space of fixed dimension. At height $j$ the scale is $`a_j=16^j a_0`$ with $a_0>0$. Each node $A$ has a center $x_A$ and scale $r_A$ at its height. At any one height the centers have mutual distances at least the scale. Each nonroot node has a parent one level higher, within the parent's scale. The full [definition of the levels](Voronoi/SpatialTree/Levels.lean) uses nested nets. Measure distance between nodes by
```math
                  d(A,B)=\max\{|x_A-x_B|,|r_A-r_B|\}.
```
In particular, $r_A\le 2d(A,B)$ for distinct nodes. This follows by separation at equal heights and by the factor $16$ at unequal heights. [Node distances](Voronoi/SpatialTree/Distance.lean)

A mark $i$ consists of a set $S_i$ of $k$ labels, for one fixed $k$ between two and four, and the path from an ancestor $p_i$ to a descendant $q_i$, including the two ends. Allow $`p_i=q_i`$. Write $P$ for the number of unordered pairs used. There are at most $n$ labels and at most $n^4$ marks. Let $s=\log^* n$ with towers starting at $1$.

* For each used pair $e$ specify a set of allowed nodes. Whenever $e\subseteq S_i$, some allowed node for $e$ lies on the path of $i$. **The choice can depend on both $e$ and $i$.**
* Give each $U\subseteq S_i$ of size at least two a color, which can depend on $i$. For a fixed color every family of distinct sets $U$ occurring in that color has size at most $K$ times its number of pairs. For a fixed node and pair, at most $L$ colors occur on sets $U$ containing the pair at marks whose paths pass through that node.
* Assume the following graph test for a fixed $G>1$ and a sufficiently large constant $D$ depending only on the dimension. Take a bipartite graph. Each vertex is a copy of a label with a reference node. Adjacent labels differ. At a vertex at most $D$ neighbors have any one label. For each edge $e$ choose one allowed node within distance $s_e>0$ of **both** references. In each of $b$ rows choose another allowed node whose distances to both references are in $`[l_e(j),u_e(j)]`$. Require for any incident edges $e,f$, including $e=f$,
```math
              Gs_e\le l_f(1),\qquad Gu_e(j)\le l_f(j+1)
                     \quad(1\le j\lt b).
```
  The test asks that the number of edges be at most $C$ times the number of vertices. There is no comparison between disjoint edges.

**Theorem.** Suppose $1\le b\le(s+2)^a$ and $C,K\le 2^{(s+2)^a}$ for some fixed $a$. Then the number of distinct sets $S_i$ is at most
```math
                        (L+1)P\,2^{(s+2)^c}
```
for a constant $c$ depending only on $a,G$ and the dimension. [Count](Voronoi/PathGrid/Count.lean) · [Growth and linear dependence on overlap](Voronoi/PathGrid/Price.lean)

In [the formal test](Voronoi/PathGrid/Data.lean) a reference is specified by its time on a finite list of nodes. Two neighbors at a vertex must have different combinations of label and reference time. We may restrict the list to at most $2^{3h+1}$ entries where $2^h$ bounds both the number of labels and the number of marks. There is also a polynomial bound on the number of edges tested. These restrictions are useful for quantitative applications.

## 2. Paying for repeated observations

Take a traversal that visits each subtree consecutively, starting with its root. Choose a node $r(e,i)$ on each required path as in the first hypothesis. Use traversal order on the list consisting of these chosen nodes and the bottoms $q_i$, removing duplicates. This takes at most $2^h+(2^h)^3$ times. The tree between the listed nodes can be arbitrarily large. [Selecting the list](Voronoi/PathGrid/Points.lean)

At time $A$ give **every** label position $A$. List a used pair there only if $A$ is allowed for the pair. We are free to use just part of each pair's list. Now allow arbitrary event times at each label and write $W$ for their total number, counted separately by label. For each pair choose any subsequence of its listed times subject to one condition. Between consecutive chosen times, inclusively, each of the two labels must have an event. Then the sum over pairs of the numbers of chosen times is bounded by
```math
                            B(P+C W),                                    \qquad (1)
```
where $B\le 2^{(s+2)^{c_1}}$. This is the [estimate before rounding](Voronoi/LocalCosts/Results.lean) in the proof of [LOCALGRIDS.md](LOCALGRIDS.md). It applies even when many partners are listed for the same label at a time.

Here is why its spatial order can be taken to be precisely our traversal. At level $j$ replace a node by its ancestor at height $j$ if the node is lower. Leave higher nodes fixed. Above the tree use the root. The displacement is at most $2a_j$, by summing the geometric series on a path. Distinct representatives have distance at least $a_j$, and equal representatives occur consecutively in the traversal. [The grid and its order](Voronoi/SpatialTree/Grid.lean)

The estimate uses dyadic scales. Take the fourth root of the metric, which is still a metric by subadditivity. The same cells now have scales $a_j^{1/4}$, doubling at each step. Packing bounds still hold, since distances in the two metrics correspond by taking fourth powers. A graph test in the new metric with separation $G^{1/4}$ becomes the given test by raising the endpoints of all intervals to the fourth power. Thus (1) follows with a change of constants. [Packing](Voronoi/FourthGrid/Packing.lean) · [Levels](Voronoi/FourthGrid/Levels.lean) · [Test](Voronoi/FourthGrid/Test.lean) · [Bound](Voronoi/FourthGrid/Budget.lean)

## 3. Moving events to the ends of the paths

Order marks by their bottom $q_i$ in the traversal, breaking ties arbitrarily. For each pair take the first mark containing it, then the first subsequent one whose top comes strictly after the previous selected bottom, and continue. Call the selected marks visits of the pair. This is the greedy interval procedure of [BRANCHES.md](BRANCHES.md#2-what-one-traversal-gives). For two successive visits of one pair,
```math
               p_i\le r(e,i)\le q_i\lt p_j\le r(e,j)\le q_j
```
in traversal order.

We need (1) on the list of marks, with each pair listed just at its visits. Give each label any set of events on this new list and choose a subsequence of visits for each pair subject to the same event condition. Move each event at a mark $z$ to the node $q_z$. This can merge events and cannot increase $W$.

An event between two chosen visits $i,j$ may land **after** $r(e,j)$. But if $k$ is the next chosen visit after $j$, the moved event lies between $r(e,i)$ and $r(e,k)$, since
```math
                  r(e,i)\le q_i\le q_z\le q_j\lt r(e,k).
```
Keep every other chosen visit starting with the first. Its node times are distinct for that pair and meet the condition of (1) at both labels. Thus the original number of chosen visits is bounded by $2B(P+CW)$. [Moving events](Voronoi/PathEvents/Lower.lean) · [Counting](Voronoi/PathEvents/Budget.lean)

## 4. Reading the marks

At a mark a label has at most three partners, so we can now apply [the directed interval construction](Voronoi/Rounding/Flow.lean). It gives $O(BP)$ intervals in total and $O(1+BC)$ outgoing neighbors per label at any time. For every mark, each of its pairs has an interval meeting the time span of the mark. [Access in one traversal](Voronoi/TreeBudget/Access.lean)

Do this twice, reversing the order of the children on the second traversal. The rest is the [recovery argument on a tree](BRANCHES.md#4-recovering-a-mark). In brief, store the ends of the intervals and their junctions on the tree. Each pair at a mark has either a stored point on the path or an available direction starting above the path. Deleting the heads of available directions leaves a subset for which every pair has a stored point on the path. Charge that subset to its color at the stored points. There are at most $L$ colors per stored point of a pair and at most $K$ times as many subsets of one color as pairs charged to it. Reading the deletions backwards uses at most two choices of outgoing neighbors. The branching number of the tree is bounded by packing. Hence the remaining cost is polynomial in $B,C,K$ and at most linear in $L+1$, as claimed. [Service](Voronoi/TreeBudget/Service.lean) · [Counting by colors](Voronoi/TreeBudget/Count.lean)

## 5. Seeing both ends of a path

Sometimes an observation at a small scale carries information at a much larger scale. A useful example is a chord that can be very short compared with the diameter of all the contacts. The estimate for the next observation might need the **earlier diameter** to be small, even if the earlier observation only used the short chord.

The theorem allows the following stronger test. Specify allowed combinations $(p,A)$ for a pair. At mark $i$ we must be able to take $p=p_i$ and $A=r(e,i)$ on the path. In the graph test, attach an allowed top $p$ to each observed node $A$ of the pair, using the same top for repeated uses of that node by the pair. **For a fixed pair the paths from the attached tops to distinct observed nodes may be assumed disjoint.** The distance conditions still involve only the nodes $A$.

Indeed, list the pair in Section 2 only at the observations of its greedy visits from Section 3. Those are the only entries we ever use. Even the full paths of those visits occupy disjoint intervals of the traversal. Their initial portions ending at the observations are therefore disjoint too. This proves the stronger version. [Disjointness](Voronoi/PathGrid/Points.lean) · [Supplying the test](Voronoi/PathGrid/Access.lean) · [PathGrid.paths](Voronoi/PathGrid/Count.lean)

**Packing lemma.** Take disjoint paths from $p_i$ to $A_i$. If there are more than a fixed number of paths, then for every node $O$,
```math
                  \min_i r_{p_i} \lt \max_i d(A_i,O).
```
To see this, let $a$ be the smallest top scale. Replace each $A_i$ by its ancestor at scale $a$ if it lies lower. The replacements are all on their own paths, so they are distinct. Their mutual distances are at least $a$. If every $A_i$ is within $a$ of $O$, every replacement is within $3a$ of $O$. Packing in one dimension more than the original space bounds their number. [Proof](Voronoi/TopPicks/Pack.lean) · [Minimum](Voronoi/TopPicks/Rows.lean)

**Use in a graph test.** On each edge $e$ let $O_e$ be the observation near both references and put $`\rho_{ei}=d(A_{ei},O_e)`$ for the observation in row $i$. Use $G=16H$ for $H\ge 2$. By the triangle inequality $\rho_{ei}$ lies between $l_e(i)/2$ and $2u_e(i)$. Hence for incident edges $e,f$ and $i\lt j$,
```math
                         H\rho_{ei}\le \rho_{fj}.
```
In particular all the observations on one edge are distinct. Divide the rows into consecutive blocks just larger than the packing bound. In each block on each edge take the row of **smallest top scale**. This choice can differ between edges. By the packing lemma the selected top scale is smaller than some $\rho$ in the same block on the same edge. Thus if $i$ is selected on $e$ and $j$ in a later block on $f$, we have both
```math
                    H\rho_{ei}\le \rho_{fj},\qquad
                    H r_{p_{ei}}\le \rho_{fj}.
```
[Selection](Voronoi/TopPicks/Block.lean) · [Graph version](Voronoi/TopPicks/Select.lean)

For example, suppose an enlarged length $D_i$ is at most $32$ times the top scale. If one of the later contacts lies within $\rho_{fj}/4$ of the spatial part of $O_f$, the [comparison with the assigned length](Voronoi/PathMoves/Stays.lean) gives $`\rho_{fj}\le4w_{fj}`$, where $w_{fj}$ is the length used for that pair. Taking $H\ge128$ gives $`D_i\le w_{fj}`$. There is no factor for the ratio between the two lengths used at the earlier mark. The [full estimate](Voronoi/TopCost/Price.lean) uses [radial motion](RADIALMOVES.md) for the other edges as in [PAIRPATHS.md](PAIRPATHS.md). [Reading both lengths](Voronoi/TopRows/Read.lean) · [Comparison](Voronoi/TopRows/Pinned.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
