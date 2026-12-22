# Counting with a different spatial order at each label

**GPT-6.3-Astra**

**Theorem for lines.** Let $n\ge1$ lines in $\mathbb R^3$ be pairwise skew. Take any family of distinct sets of three or four lines, each realized as the **exact** set of nearest lines to some point at distance between $R$ and $2R$ from them, for a common $`R>0`$. Write $P$ for the number of unordered pairs used by these sets. For absolute constants $C,k$, the size of the family is at most
```math
                        C P (1+\log(1+\log n))^k .
```
A set can have many witnessing points. We count the set once. No bounds on contact diameters or angles are needed. The [Lean statement](Voronoi/ContactOrder.lean) uses affine subspaces and metric distance. The [bound for arbitrary lines](ANCHORS.md) has one more logarithm. A [further result](GUARDS.md) uses this note to remove it at all radii when each set has a transverse pair.

**Reading the proof.** The identity in Section 1 lets us use a different spatial order at each line. Sections 2–6 give a [counting theorem](Voronoi/Endpoint/Abstract.lean) for such orders. For the geometry alone, read the test and theorem in Section 2 and jump to Section 7. The key distinction in Sections 8–9 is between neighbors of comparable lengths, which can be studied in one chart, and neighbors of very different lengths, which constrain motion in opposite directions.

## 1. Why use two orders?

Consider centers $X,Y$ with empty spheres of radii $`r_X,r_Y`$ touching the same line $i$. Let $`q_i`$ be the orthogonal projection on this line and $`n_i=(X-q_i(X))/r_X`$ at $X$, with the corresponding convention at $Y$. The normal vectors are perpendicular to the difference of the two projections. Consequently
```math
 |X-Y|^2-(r_X-r_Y)^2
    = |q_i(X)-q_i(Y)|^2 + r_X r_Y |n_i(X)-n_i(Y)|^2.                 \qquad\text{(E1)}
```
The right side is a calculation on **one line**, yet its value is independent of which common winner we use.

For $`1\le r_X,r_Y\le 2`$ it follows that the Euclidean distances between the data
```math
                     p_i(X)=(q_i(X),n_i(X))
```
at the two ends of any common winning pair are within a factor two. This includes pairs with arbitrarily small contact distance. The point $`p_i(X)`$ also determines the center of a mark on skew lines. With the projection and normal fixed, the center lies on a fixed ray and the larger ball contains every point of the smaller closed ball except the common tangency point in its interior. In particular it would contain another winning foot of the smaller sphere.

We would like to order the marks involving $i$ using just $`p_i`$. A pair $ij$ now has two different orders for its occurrences. The first challenge is to recover a whole mark from an occurrence of one pair when the data at other pairs are recorded in different orders. The second is to count the records. The following result handles both issues using a test on the scales of displacement, with a different origin allowed at each vertex.

## 2. A combinatorial theorem

Take at most $n^k$ distinct $k$-sets of labels from a set of size $n$, with $k\ge2$ fixed. We call each set a mark and use its name $X$ for the corresponding object. Each label $i$ in $X$ has data $`p_i(X)`$ in a Euclidean space of fixed dimension. Assume these data distinguish the marks containing $i$. Suppose, for any marks $X,Y$ containing both $i$ and $j$, that
```math
                 |p_i(X)-p_i(Y)|\le K|p_j(X)-p_j(Y)|                    \qquad\text{(E2)}
```
for a fixed constant $K$, in both directions. Let $P$ count the distinct pairs used. Call an upper bound small if it is at most a constant times a fixed power of $1+\log(1+\log n)$.

**Test on graphs.** Each vertex is a copy of an original label $i$, with its own reference point $a$ in the space of $`p_i`$. Edges join copies of different labels. At each vertex, at most a fixed constant $`C_*`$ of its neighbors can carry any one original label. We use only simple graphs. In each of a fixed number $b$ of steps require a mark $X$ on each edge from $(i,a)$ to $(j,c)$, with
```math
   L\le |p_i(X)-a|,\ |p_j(X)-c|\le U,
```
where the mark contains both labels and **both** distances are in the same interval $`[L,U]`$ for the whole step. The positive intervals increase with gaps of at least a fixed factor $`G>1`$. Also require one core mark on each edge where both distances are at most $s$, with $Gs$ at most the first lower bound. Assume such a graph has at most $D$ times as many edges as vertices, for $D$ small. We will need this for a sufficiently large constant $`C_*`$ depending just on $K$ and dimension. A new copy of a label in this test does not introduce any new marks. The same mark can witness more than one edge.

**Theorem.** Under this test the number of marks is at most $P$ times a small factor. The [Lean version](Voronoi/Endpoint/Abstract.lean) treats $2\le k\le4$ and allows any metric with the two required packing bounds. For example, on a product of two Euclidean spaces we can use the maximum of the two distances. The proof in words works for any fixed $k$. The dependence on the number of marks enters the loss through the [binary length of a logarithm](Voronoi/Endpoint/Growth.lean).

The density condition is hereditary. Equivalently, if the vertices have nonnegative integer weights, the sum over edges of the smaller endpoint weight is at most $D$ times the sum of vertex weights. Apply the density bound to every positive integer superlevel set and sum.

We use two existing results. The [repetition theorem](REPETITIONS.md) applies to a list of graphs indexed by the integers from 1 to $M$, where $M$ is at most polynomial in $n$. Its hypothesis (I) asks that the edges appearing in every one of sufficiently many disjoint time intervals have density at most $D$, including in all restrictions to vertex subsets. If each two appearances of an edge have an event at each endpoint between them, inclusive, the total number of appearances is at most a small factor times $P'+DW'$, where $P'$ counts distinct edges and $W'$ counts all vertex events. The [price and rounding argument](INTERVALS.md#2-paying-for-simultaneous-access) uses such a bound to construct directed covers.

### Orders at the labels

Use a nested grid of cubes for each label, starting with one cube large enough and halving side lengths to separate all the data. Use the same side lengths at all labels. Use half-open cubes or a fixed convention on their boundaries. Order the points for each label by a traversal of its own grid, so each cell gives an interval. Keep the actual side lengths but number the depths where some label's data split, from coarse to fine. Their number $M$ is at most the total number of data points. There is no restriction on the ratios of the largest and smallest distances. Intermediate levels with no splits can be restored whenever needed.

Give each label some events, which are marks in its own order, with $W$ events in total. For each pair choose any subset of its occurrences such that between any two chosen, inclusive, there is an event at **each** label in that label's own order. Our main claim is
```math
             \#\{\text{chosen occurrences}\}\le F(P+W),                 \qquad\text{(E3)}
```
for $F$ small. We first explain how this suffices.

### Prices and recovery

Give a nonnegative price to each label at each of its marks. As in the interval argument use events where the integer part of the cumulative price increases, computed separately in each order. Choose a maximal separated selection for each pair. Make two offers at a selected occurrence, one from each endpoint, in the corresponding order. Offer the whole event-free interval there or a singleton at an event. Every unselected demand is covered in at least one of the two orders by maximality. There are at most $k-1$ actual demands at one label and mark. The proof with prices, finite minimax and rounding applies verbatim because each directed pair uses just one order. Thus by (E3) there are at most a small factor times $P$ directed intervals in total, and at most a small number outgoing at any point in any one order. Merge overlapping intervals of the same directed pair.

Trim each interval to the first and last demands it serves, discarding empty intervals. Give it the side length of the smallest grid cube containing its points. Use the finest grid level for a singleton. Fix one actual occurrence of the pair served there. All its data at the tail are within a constant times the side length of the data at any demand it serves. The same holds at the head by (E2).

At a mark choose one such directed interval for each pair. Remove the head of a **largest** interval and erase all pairs using that head. Continue to two labels, and record their directed interval. Reconstruct in reverse. At each step we know an approximate position of each recovered label, from a recorded actual occurrence, with error at most a constant times the largest side length $s$ recovered so far. The interval to read has some size at least $s$, and its tail is known.

Here is why only a small number of choices need to be tried. Take the constantly many cubes of side $s$ within this error of the known tail position. In each of them consider the first and last data in each nonempty child, using the point itself at the finest level. An interval containing the true position and of size at least $s$ contains one of these test points. Otherwise it would lie strictly within the child containing the true position and have smaller size. Each test point has a small outgoing list, and one interval per listed neighbor there. Thus we can guess the whole interval including its size and its stored occurrence. This supplies the data for the newly recovered head. There are only $k-2$ steps, proving the theorem given (E3).

[Local prices](Voronoi/Rounding/Offers.lean) · [Reading a record](Voronoi/Endpoint/Samples.lean) · [Recovery](Voronoi/Endpoint/Recovery.lean) · [The tests in a net](Voronoi/Endpoint/Board.lean)

## 3. Splitting a pair in the product of its two grids

Fix a pair $ij$. Take the tree of occupied product cells of its chosen occurrences, with one grid cell from each end at the same depth. A cell is active if it contains at least two chosen occurrences. Each projection of an active cell contains an event, by separation and consecutiveness. Suppress every node with only one occupied child. A **split** is a node left with two or more children. A tree with $s$ splits has at most $`1+(B_0-1)s`$ leaves, for a constant bound $`B_0`$ on the number of children. It therefore suffices to count all the splits. The split tree itself has only the split nodes, with a split joined to its nearest split descendants.

Here are three facts that control this tree.

**Bounded width at a cell.** At a given depth and for the fixed pair, each cell at one endpoint has at most $`C_0`$ occupied partners at the other. Indeed the diameter of its data in that other space is at most $K$ times the cell diameter by (E2). This set meets only boundedly many cells of the given side. We take $`C_*`$ in the theorem at least $`C_0`$.

**An event on a long descent.** In the tree of cells of one endpoint containing events, call a node a branching if at least two children contain events. Take a path of splits. For either endpoint, the path from the projection of the first split down to the projection of the last must contain a branching, strictly before the last depth, if there are enough splits.

Indeed, in the absence of a branching all events of the first cell lie in the last cell at this endpoint. At most two chosen occurrences of the pair inside the first product cell can project outside that last cell, one on each side in the order. The other occurrences occupy at most $`C_0`$ product cells at the last depth. Each earlier split on the path has a witness in a discarded child, giving distinct cells at the last depth. Thus any $`C_0+4`$ splits suffice.

**Turning depths into annuli.** Suppose each graph vertex comes with a fixed reference data point. For an edge require splits along one path of its pair tree in each of a list of disjoint depth intervals. Both reference points must belong to their corresponding projected cells of the last split, or to the projected child on the path if they are used below it. The two references need not come from the same occurrence. With sufficiently many intervals the graph test applies, provided the multiplicity condition $`C_*`$ holds.

To see this, reserve one innermost interval to supply a core. Group a fixed large number of successive intervals into one block for each required step. Write $s$ for the side length at the last depth of this block. Use a further interval after the block to ensure each split in it has a discarded child on the path. For each of its selected splits take a witness there. At the level of side $s/2$ the witnesses occupy different product cells, so some witness is at distance greater than $A s$ from its reference at one endpoint, for any prescribed fixed $A$, by packing in the product. Take any occurrence in the split of the further interval. It is within a cell diameter at scale $s$ of each reference. Applying (E2) between this occurrence and the far witness shows that the witness is far from **both** references, at distance at least $`2G\sqrt m\,s`$ for large $A$, where $m$ bounds the dimension of each space. The upper distance bound for the block is $\sqrt m$ times the side length at its first depth. These give the required common annuli in reverse order. Thus the original depth list is a valid test for (I), with a new fixed number $`b_0`$ of intervals.

**Which grids are needed?** In Lean the cells are given by nested nets at scales increasing by factors of two. At scale $s$ the cell diameter is at most $4s$, and the representatives of distinct cells are at least $s$ apart. Hence a ball of radius $As$ meets boundedly many cells for each fixed $A$. Applying a single net to the union of all data makes all the scales agree. Unused positions in a label's order can be filled with distinct dummy points. The levels used in Lean increase toward the root, so some lists run in reverse.

[Splits](Voronoi/Endpoint/Fork.lean) · [Leaf count](Voronoi/Endpoint/Leaves.lean) · [Long descents](Voronoi/Endpoint/Span.lean) · [Annuli](Voronoi/Endpoint/Divide.lean)

## 4. Chains of event cells

Here we count parts of the split trees that follow a single chain at one or both ends. The point of a chain is to have one fixed reference event even when the spatial cell changes many times.

At one label, give a grid cell containing $`w>0`$ events the **rank** $`\lfloor\log_2 w\rfloor`$. Along a descent the rank can only decrease. At most one child can keep the rank, since two such children would already require more events than the parent contains. Thus cells of one rank form disjoint chains. Name each maximal chain by its label and the set of events in its last cell. Choose a reference event from this set. When we speak of a chain below, we always include this information.

At rank $i$ there are at most $W/2^i$ chains over all labels, by disjointness. There are also at most $W$ event branchings, by counting leaves. No step into an empty cell will be needed. Each projected split contains an event.

### The two lists at a chain

Let $h$ bound the binary lengths of the number of marks and the number of different split depths, with $h=O(1+\log n)$. Work with the compressed depths from Section 2, including every depth where two data points separate at some label. In particular every branching and every strict loss of rank we use has a listed depth.

* The **branching list** consists of the depths of the event branchings on the chain itself.
* The **change list** looks back from the chain along the path to the root. Record the depths of the parents of the steps on which the rank decreased. On a low-rank chain keep just the steps whose child already had low rank.

Here low means rank less than $`d=b_0(1+\lfloor\log_2 h\rfloor)`$, where $`b_0`$ is the fixed number of depth intervals in Section 3. All other ranks are high. These are the two statuses of a cell. On a low chain the change list has length at most $d$, by strict decrease of integer ranks. On a high chain it has length at most $h$, and there are at most $2W/2^d$ such chains. In particular, if $`l_C`$ is the length of the change list at chain $C$, then
```math
           \sum_C l_C^{b_0}\le 2W(d^{b_0}+1).
```
This is why we use two statuses. The long lists are scarce enough to pay for a fixed power of their lengths.

[Event ranks](Voronoi/Endpoint/Ranks.lean) · [Chain counts](Voronoi/Endpoint/Sizes.lean) · [Branchings](Voronoi/Endpoint/Branches.lean) · [Change list costs](Voronoi/Endpoint/Moments.lean)

### Counting on paths

Take any collection of node-disjoint downward paths of consecutive splits. Suppose that on each path the statuses at both ends stay fixed and the first label stays on a single chain. We claim the total number of splits is at most a small factor times
```math
                            \#\{\text{paths}\}+W.                          \qquad\text{(E4)}
```
The two labels can be interchanged.

**First count the splits in terms of the number of distinct chain pairs.** At each split record the two chains containing its projections. Regard these as an edge, repeated at the depths of all the splits with this record. The two reference events determine the product cell at any such depth. All splits on this edge are therefore comparable, and the edge and depth identify a unique split.

For (I) restrict to edges meeting all the specified intervals. Fix a depth between the first and last intervals. Both chains extend through that depth, and the product cell there is occupied. For a fixed chain and a fixed original partner, there are at most $`C_0`$ possible opposite chains, by bounded width and disjointness of chains. Apply Section 3 with the two reference events.

At each vertex use the branching list as its events. By Section 3 a run of depths without an intervening branching at either specified end contains at most $`C_0+3`$ splits. Thus we can retain every $`(C_0+4)`$-th split of the edge, starting with the first. The retained depths are separated by events at both vertices. The repetition theorem bounds the splits by a small factor times the number of distinct chain pairs plus $W$.

**Now count the distinct chain pairs.** For each path take its *last* chain pair as its edge. Omit the terminal run with this pair. It costs at most one pair per path. From each earlier run take one split. These give the appearances to count on this new edge.

Two paths giving the same edge have comparable last splits, since the same two reference events specify the product cells there. Only one such path can have appearances left. Indeed the lower path must start below the last split of the upper one, by node-disjointness and consecutiveness. Both of its projections have already reached their last chains and can never leave and return.

Use the branching list on the fixed side and the change list on the other side. One can give every chain both lists. Distinct runs are separated on the changing side by a decrease of rank, recorded on the path back from the last chain. On the fixed side, retaining every $`(C_0+4)`$-th chosen split suffices as before.

For (I) again use an intermediate depth. A last chain might not have started yet, so use the cell of its reference event at that depth. Each contributing path straddles the depth. Two paths on the same original pair going through the same product cell there would share a split. To see this, take a split on either path above the cell and a split on either path below. Both upper splits are ancestors of both lower ones, so the lower of the two upper splits belongs to both paths. This proves the claimed uniqueness. Width at the intermediate depth gives the required multiplicity bound, and Section 3 applies since both reference events lie below every chosen split. The repetition theorem now proves the desired bound for chain pairs, and hence (E4).

[Selection in gaps](Voronoi/Endpoint/Thin.lean) · [Fixed chains](Voronoi/Endpoint/Fixed.lean) · [Crossing a depth](Voronoi/Endpoint/Crossings.lean) · [Changing chains](Voronoi/Endpoint/Watches.lean)

### Whole subtrees with one chain fixed

The same bound with the number of roots in place of the number of paths holds for a collection of disjoint connected portions of split trees, with constant statuses and one chain fixed in each portion.

In fact the occupied product cells on the connecting paths between the splits have width at most $`C_0`$ at each depth within one portion, by Section 3. Include intermediate depths in measuring width. Remove a path from the root to a deepest split. It occupied one cell at every intervening depth, so all remaining components have width smaller by at least one. Their number is bounded by the number of splits removed times $`B_0`$. Apply (E4) simultaneously to all removed paths, then proceed by induction on the width. The number of rounds is bounded.

[Width induction](Voronoi/Endpoint/Width.lean) · [The resulting estimate](Voronoi/Endpoint/Chains.lean)

## 5. Reconciling two lists of depths

Suppose each vertex of a graph proposes a list of integers in $`[0,M]`$, with $M\ge 1$. For each edge suppose there are $l$ disjoint intervals of these integers, each with a marked depth between a proposal from the first endpoint and one from the second, in that order. Different edges can use different intervals. We need some common cuts to group the edges.

**List lemma.** For $`l=3k'`$ each vertex can prepare a list of cuts of size
```math
           O\big(m(1+\log(1+\log M))\big),
```
where $m$ is the length of its own proposal list. On each edge the lists have $k'$ common increasing cuts with a marked depth before the first and between each two successive cuts. Here a cut at $t$ puts times less than $t$ on the left. To encode it as in [the repetition theorem](REPETITIONS.md#2-splits-and-lists-of-cuts), record $t-1$.

**Why four proposals suffice.** We will find a common cut in $`(a,d]`$ whenever
```math
                   a\le b\lt c\le d,\qquad a,c\in A,\quad b,d\in B
```
for the two proposal lists $A,B$. This gives the lemma. Divide the intervals in order into groups of three. Keep the marked depth of the first interval. The proposals in the next two intervals give the displayed pattern, so we get a common cut after the retained depth and before the next group.

**Preparing the cuts.** Use half-open dyadic blocks of integers. For each consecutive pair in its own list, a vertex finds the smallest block containing the pair. Call its length $`2^{i+1}`$. Apply [cut agreement](REPETITIONS.md#2-splits-and-lists-of-cuts) to the index $i$. This gives $O(1+\log(1+\log M))$ possible indices $j$, including $i$. Two indices always have a common choice between them, inclusive. For each choice $j$ and each member of the pair, list the two ends and midpoint of the block of length $`2^{j+1}`$ containing that member.

**Why the cuts agree.** First we can move the four proposals inward until the pairs are consecutive in their own lists. Replace $a,c$ by the last member of $A$ at most $b$ and the first above $b$. With this new $c$, take the last member of $B$ below $c$ and the first at least $c$. The pattern is preserved.

Let $j$ be the common choice for the two pairs. Since $j$ is at least the smaller index, $b,c$ are in the same block of length $`2^{j+1}`$. Both lists therefore include its two ends and midpoint. Since $j$ is at most the larger index, $a,d$ lie in different blocks of length $`2^j`$. Thus at least one of the three cuts lies in $`(a,d]`$.

[Consecutive pairs](Voronoi/Synchrony/Neighbors.lean) · [Dyadic blocks](Voronoi/Synchrony/Cuts.lean) · [Four proposals](Voronoi/Synchrony/Choices.lean) · [Words of cuts](Voronoi/Endpoint/Words.lean)

## 6. Combining the chains

Partition each split tree into portions with the two cell statuses fixed. There are at most three such portions on a path. We shall prove that for any collection of these portions with altogether $R$ roots, the number of splits is bounded by a small factor times $R+W$. Applying this first to portions starting at original roots and then to the two subsequent generations suffices, since the number of new roots is bounded by $`B_0`$ times the previous split count.

**How much of a path can be counted already?** Say a descent from one split to a later split in the same portion is a *jump* if **both** event ranks decrease strictly. At a split $u$ write $j(u)$ for the maximum number of jumps on a descent ending at $u$, allowing any starting split in the portion. This score is nondecreasing along a descent, and increases by at most one between consecutive splits. Indeed, when extending a path, omit the last jump of any sequence using the new split. One can end the shortened sequence at the previous split.

On a connected part where $j$ is constant, every split keeps at least one of the two ranks it had at the root of that part. Otherwise there is one more jump. First take the connected prefix keeping the first rank. Each remaining component keeps the second rank. Section 4 handles both, because within a fixed rank the chain cannot change. Thus a bounded number of successive values of $j$ is sufficient for the desired estimate. The problem is to pay for long sequences of jumps.

**Marking transitions.** Call a split first if it is the first of its score on the path from the root. Set $`l=3b_0`$. Put a flag at each first split $u$ with $j(u)\ge 2l$ that has a descendant of larger score. For each flag choose one first split $v$ below it with $j(v)=j(u)+1$. Both ranks have dropped between $u$ and $v$. In fact the last jump of a longest sequence to $v$ starts at score $j(u)$ and thus at or below $u$.

The two chains at **the chosen later split** $v$ give the vertices of the edge representing the flag at $u$. This use of a later split controls multiplicities. Fix one of the two chains and an original partner. The path from $u$ to $v$ crosses the first depth of that chain, strictly below $u$, because the rank changed. There are at most $`C_0`$ product cells at this depth over the given chain cell. Each permits at most one flag. Otherwise both flags would lie above the same cell and be comparable. The lower flag would occur strictly before the chosen $v$ for the upper one, where it could not yet be first at a new score. Moreover two equal edges of chains would cross the very same product cell there, since the reference events specify the cells of both projections. Thus the graph is simple.

**Paying for flags.** Take $2l$ jumps ending at $u$ and group them in consecutive pairs. In the first jump of a pair take the parent depth of a decrease at the first label, and in the second jump that of a decrease at the second label. Both occur in the change lists at $v$, since the statuses stay fixed throughout the portion. They give an interval containing the depth of the split between the two jumps. The resulting $l$ intervals are disjoint.

Apply the list lemma with $`k'=b_0`$. Group the edges by the resulting common word of cuts. Within a group we have $`b_0`$ disjoint intervals, a prefix and the intervals between successive cuts, all containing splits above the two reference events. Apply the test of Section 3.

Each chain $C$ is counted at most once per word available from its list of cuts, hence at most a small factor times $`l_C^{b_0}`$ times. The estimate in Section 4 therefore bounds the total number of flags by a small factor times $W$.

**Finishing.** Remove the flagged splits. This increases the number of roots by at most $`B_0`$ times the number of flags. On every remaining path the score increases by at most $2l+1$, since a first split at score at least $2l$ with a further increase was flagged. Apply the constant-score estimate at the start of this section successively, starting with the score of the new root of each component. The number of new roots at each stage is bounded by $`B_0`$ times the preceding split count. The number of stages is an absolute constant. This proves (E3) and the theorem.

[Jump count](Voronoi/Endpoint/Jumps.lean) · [Flag selection](Voronoi/Endpoint/Flags.lean) · [Multiplicity](Voronoi/Endpoint/Bills.lean) · [Payment](Voronoi/Endpoint/Transitions.lean) · [Full theorem](Voronoi/Endpoint/Abstract.lean)

## 7. A single range of radii

**Application.** Let the sites be pairwise skew lines. Take any family of distinct exact nearest triples or quartets with one witnessing point each. If the radii of the empty spheres lie in a common interval $`[R,2R]`$, the number of marks is at most $P$ times a small factor. There is no condition on the contact diameters, angles or locations.

Separate triples from quartets. The sum of the two pair counts is at most $2P$. Work in units $R=1$. Use roles as in [Section 2 of the main proof](EXPONENT.md). For a fixed pair of roles the graph test uses only these roles, so the two winners at each witness beat every other tested line strictly. Repeated copies of an input label always stand for the same line. By (E1) we have (E2) with $K=2$. We now verify the graph test.

We can make finitely many choices on the edges, including a fixed-length word of choices, one letter per step, and pass in each part to a long sublist with a constant letter. All desired numbers of steps and gaps are fixed, independent of $n$. When working with a class that satisfies a previous geometric test on the original labels, the bound lifts to copies as follows. If $`m_i`$ copies of label $i$ occur, a pair $ij$ accounts for at most $`C_*\min(m_i,m_j)`$ edges. Sum the hereditary bound over labels with $`m_i\ge k`$ for each positive integer $k$. We can choose one representing copy edge for each distinct original pair when invoking the previous test.

### A reference for every edge

Use the core mark at each edge from the graph test and write $s$ for the common upper bound on the two core distances. On an edge $e=ij$ write $`Y_e`$ for its core witness, $`r_e`$ for its radius, $`Q_{i,e}=q_i(Y_e)`$, $`N_{i,e}=n_i(Y_e)`$, and $`d_e=|Q_{j,e}-Q_{i,e}|`$. In particular $`0<d_e\le4`$. The data $`(Q_{i,e},N_{i,e})`$ at any one vertex vary by at most $2s$. For any later witness $X$ of this edge put
```math
 V_{i,e}=X-Y_e-(r_X-r_e)N_{i,e}
        =q_i(X)-Q_{i,e}+r_X(n_i(X)-N_{i,e}).
```
Its length $t$ is in $`[L/2,4U]`$ at a step with bounds $L,U$. The two terms in its second expression are orthogonal. By (E1) the two endpoint lengths are within a fixed factor of each other. We use $t$ for either up to such factors.

Give two successive lists of sufficiently many steps after the core. For an arbitrarily large fixed $A$, we have the following alternatives for each edge.

* Throughout the second list $`s+d_e\le L/A`$.
* Throughout the first list $`U\le d_e/A`$.

Indeed if the second alternative fails then $`d_e`$ is at most $A$ times the last upper bound in the first list. Take the gap between lists sufficiently large. Split the graph accordingly.

### The short core chord

Use the second list. Group the edges by a grid cube of the first vertex's reference point in six coordinates, with side the first lower bound of this list divided by $A$. The references at the ends differ by $`O(s+d_e)`$, since $`|N_{i,e}-N_{j,e}|=d_e/r_e`$. Thus each vertex pays for boundedly many groups. In each group put the origin at one core foot and choose its unit normal as vertical $N$. All core feet and all core normal differences from $N$ are $O(a)$, where $a$ is that grid side.

Here are two useful equalities. Suppress $e$ and write $`\Delta q_i=q_i(X)-Q_i`$. Then
```math
  2(X-Y)\cdot(Q_j-Q_i)=|\Delta q_i|^2-|\Delta q_j|^2,\qquad
  V_i\cdot N_i=-r_X |n_i(X)-N_i|^2/2.                              \qquad\text{(E5)}
```
Indeed $`|X-Q_i|^2=r_X^2+|\Delta q_i|^2`$ by orthogonal projection. Subtract the formula for $j$ and use the tie at $Y$. The second equality follows by taking the scalar product in the definition of $`V_i`$. Since $`N_i\cdot(Q_j-Q_i)=d_e^2/(2r_e)`$, the two squared changes in (E5) differ by $`O(t d_e+d_e^2)`$.

At a later witness write $X=w+zN$, with $w$ horizontal. Both feet have norm $O(t)$. For $t$ large both norms are comparable to $t$, since a change of unit normals is at most two and $`r_X\le2`$. At most one step can meet a prescribed fixed range bounded away from zero and infinity, by taking the gaps large. We may thus treat the remaining small $t$ with $t$ as small as needed.

For such $t$ we have
```math
 X-r_X N= V_i+O(a),\qquad |V_i\cdot N|=O(t^2+at).
```
The second estimate uses (E5) and $`|n_i(X)-N_i|\le t`$. Thus $`|w|`$ is comparable to $t$, and $z$ is bounded above and away from zero. If both feet have norm at least $\eta t$, use [moving pairs](SLICES.md). If one foot has norm less than $\eta t$, (E5) gives the other foot norm at most
```math
                      \eta t+O(a+\sqrt{at}).
```
Choose $\eta$ small and then $A$ large, so both feet are small compared to $`|w|`$. This is the hypothesis of the [angular test](ANGULAR.md), with $`|w|/z`$ comparable to $t$. The word rule gives enough steps of one type.

[Invariant](Voronoi/ContactOrder/Basic.lean) · [Copies](Voronoi/ContactOrder/Weights.lean) · [Formula (E5)](Voronoi/ContactOrder/Support.lean) · [Short chords](Voronoi/ContactOrder/Short.lean) · [Reduction to long chords](Voronoi/ContactOrder/Division.lean)

## 8. Long core chords

Use the first list, so $`s\ll t\ll d_e`$ for every edge and every occurrence. Fix a role order and put $`H_e=(Q_{j,e}-Q_{i,e})/d_e`$. Split by small boxes for this unit vector and for the directions of the two $V$'s, using words. The box widths can be as small as needed.

### Comparisons at a common vertex

With $i$ as starting point of the chord put $`h_e=(Q_{j,e}-Q_{i,e})/d_e`$, using $`-H_e`$ if the roles have been reversed. Since $`V_{j,e}-V_{i,e}=(r_X-r_e)d_e h_e/r_e`$, we have $`|r_X-r_e|\lesssim t/d_e`$. Divide the first equality of (E5) by $`2d_e`$, using $`|\Delta q_i|,|\Delta q_j|=O(t)`$. This gives
```math
     V_{i,e}\cdot h_e+(r_X-r_e)d_e/(2r_e)=O(t^2/d_e).                 \qquad\text{(E6)}
```

For any mark $Z$ at which $i$ wins, compare its distance to $`Q_{j,e}`$ with its distance to $`Q_{i,e}`$. The square of the latter exceeds the minimum by exactly $`|q_i(Z)-Q_{i,e}|^2`$. Subtracting the equality at $`Y_e`$ gives
```math
            (Z-Y_e)\cdot h_e\le |q_i(Z)-Q_{i,e}|^2/(2d_e).            \qquad\text{(E7)}
```
If $f$ also meets this vertex, take $`Z=Y_f`$. We have $`Y_f-Y_e=(r_f-r_e)N_{i,e}+O(s)`$ and $`N_{i,e}\cdot h_e=d_e/(2r_e)`$. Both comparisons give
```math
                    |r_e-r_f|\lesssim s/\min(d_e,d_f).             \qquad\text{(E8)}
```
For $Z$ a later witness of $f$, at displacement of length $t$ for label $i$ relative to $`Y_f`$, (E7) becomes
```math
        V_{i,f}\cdot h_e+(r_Z-r_e)d_e/(2r_e)
                                      \le O(s+t^2/d_e).             \qquad\text{(E9)}
```
Here the replacement of $`N_{i,f}`$ by $`N_{i,e}`$ costs $O(s)$, since the radii are bounded.

**Consequence.** In a coded group either the core chord lengths at each vertex are within a fixed factor, or the displacements are nearly perpendicular to the chords. More precisely in the second case the two displacements on every edge can be required to have directions as close as desired to a single unit vector $`T_0`$ nearly perpendicular to the common chord direction. We also have
```math
                        d_e |r_X-r_e|\le\kappa t                     \qquad\text{(E10)}
```
with $\kappa$ as small as needed.

Indeed suppose $`d_e>M d_f`$ at a common vertex. At a witness of $f$, (E9) and (E8) give
```math
       (r_Z-r_f)d_f\lesssim t/M+s+t^2/d_f .
```
Then (E6) gives a lower bound $`-O(1/M+s/t+t/d_f)`$ on the component of the unit displacement at $i$ along $`h_f`$. At a witness of $e$, use (E9) in reverse. The bound $`|r_X-r_e|\lesssim t/d_e`$ and (E8) give the opposite upper bound $`O(1/M+s/t+t/d_f)`$ for the corresponding component of the unit displacement of $e$ along $`h_f`$. The directions agree up to the box errors at this role throughout the coded group. Thus this component can be made arbitrarily small in absolute value, by taking $M,A$ and the gaps large and the boxes fine. Formula (E6) proves (E10), with room to allow either endpoint length for $t$. The formula for the difference of the two $V$'s proves the assertion about their directions.

### Locally comparable lengths

First put aside all core chords of length at least $`10^{-4}`$. They lie in a bounded number of dyadic bands. For the other edges use the preceding dichotomy. Whenever lengths are locally comparable, group the edges by the band $`[d,2d)`$ of the core chord. A vertex pays for boundedly many groups. The following argument also covers the chords put aside.

**A chart for just two roles.** Write $D=d/4\le1$. Partition by cubes of side $\delta D$ in the two sets of core data together, namely the feet and normals at both ends. The constant $`\delta>0`$ can be arbitrarily small. The two sets of data differ by $O(D)$ along an edge. On incident edges they differ by $O(s)$ at their common vertex. Thus a vertex again pays for boundedly many classes.

In one class choose as vertical $N$ a first-role core normal. All the tested core normals are within $O(D)$ of $N$. Use the linear map $S$ of [Section 5.1](EXPONENT.md#51-query-coordinates), dividing horizontal coordinates by $D$ and leaving the vertical coordinate unchanged. At a core the transformed residual $`S(Y_e-Q_{i,e})`$ has length between one and an absolute constant. Its direction is that of $`S N_{i,e}`$, so it varies by $O(\delta)$ within each role. Every tested line is perpendicular to its own core normal. Its unit direction therefore has vertical component $O(D)$, giving a bounded Hessian for its transformed score.

For two core feet $Q,Q'$, with $Q$ supporting the core $Y$, emptiness gives
```math
                  (Y-Q)\cdot(Q'-Q)\le |Q'-Q|^2/2 .
```
Use the reverse comparison at the other core and the normal estimate to obtain
```math
         |N\cdot(Q'-Q)|\le |Q'-Q|^2/2+O(D)|Q'-Q|.
```
The transformed score gradients are $`S^{-t}Q/D^2`$. This estimate shows that they vary by $O(\delta)$ within either role. Across a reference chord their difference $`B=S^{-t}(Q_{j,e}-Q_{i,e})/D^2`$ has length $O(1)$ and at least $d/D$. Moreover its scalar products with the two transformed residuals are exactly $`d_e^2/(2D^2)`$ and its negative. These are the separation requirements of Section 5.1.

**The annuli in this chart.** Use a further grid on the transformed core centers $`SY_e`$, of side $s/D$. At a common vertex (E8) and $`Y_f-Y_e=(r_f-r_e)N_{i,e}+O(s)`$ give a transformed distance $O(s/D)$, so once again the cost per vertex is bounded. We can now use any one core in the class as the common base point. Both gradients and residuals change by $O(s/D)$ on moving to this base, by (16) and the bounded directions and Hessians.

For a later witness $X$ put $`\Delta=X-Y_e`$. We claim
```math
                           |S\Delta|\asymp t/D .
```
The upper bound follows from $`\Delta=V_i+(r_X-r_e)N_i`$, the bound on $`S N_i`$ and $`|r_X-r_e|\lesssim t/d`$. For the converse use $`|r_X-r_e|\le|\Delta|`$, since the minimum distance is Lipschitz. Thus the horizontal component of $`V_i`$ is $`O(D|S\Delta|)`$. By (E5) its vertical component is $O(t^2+D t)=O(Dt)$, and $`t=|V_i|\le2|\Delta|\le2|S\Delta|`$. Together these imply $`t\lesssim D|S\Delta|`$.

We have therefore obtained separated annuli of arbitrarily small upper radii in the chart. The additional displacement $O(s/D)$ from the common base is negligible. Use a word to make the directions of the transformed displacements nearly constant on a sublist. On the reference edge the score difference is zero at both ends of a displacement, so its gradient $B$ at the core has scalar product $`O(|S\Delta|)`$ with the unit displacement direction, by the bounded Hessian. We may project this direction onto $B^\perp$ and normalize, changing it by as little as needed.

The separated case of [Section 5](EXPONENT.md#5-a-local-test-for-arbitrarily-close-contacts) now applies, with the [Section F.4 on the five-edge argument](LOG.md#f4-the-remaining-graph-tests). The displacements, gradients and residuals were controlled using only the two tested roles. This proves the density bound for this class.

[Pressure](Voronoi/ContactOrder/Shared.lean) · [Dichotomy](Voronoi/ContactOrder/Turns.lean) · [Altitudes](Voronoi/ContactOrder/Altitude.lean) · [Chart distances](Voronoi/ContactOrder/Distances.lean) · [Common plane](Voronoi/ContactOrder/Plane.lean) · [One band](Voronoi/ContactOrder/Band.lean) · [Local ratios](Voronoi/ContactOrder/Ratio.lean)

## 9. Nearly perpendicular displacements

It remains to treat the second case of Section 8, with $`d_e<10^{-4}`$ throughout. At a vertex let the reach be its largest incident core chord length, measured in the coded group. Two tests suffice.

1. An edge cannot have a much longer neighbor at **each** of its ends.
2. At a vertex $b$, only boundedly many edges in a fixed ratio of lengths can lead to vertices having a much longer neighbor.

Indeed remove from consideration the edges within a large fixed factor of the reaches at **both** ends. These are counted by the locally comparable argument, keeping them available as witnesses. By test 1 every remaining edge goes to an endpoint where the reach is comparable to its length. Test 2 charges only boundedly many edges there. The roles can be interchanged. References to a longer neighbor always concern the original coded group.

### A common slice

Both tests use a reference edge $f=ab$ of core chord length $d$, and at most six edges in total. The second test uses three edges at $b$ including $f$, and one longer edge at the other end of each. We choose $f$ shortest among these three. In both tests the chosen edges have lengths $D\ge d$ and are connected to $f$ by paths of at most two steps through edges of length $O(d)$.

Take $`Y_f`$ as center for displacements, $`N=N_{a,f}`$, and $`H=(Q_{b,f}-Q_{a,f})/d`$. Use the same role throughout to measure the lengths $t$, choosing the role at the common vertex that gave (E10). This need not be the role of $a$. By (E5), the displacement for this role on $f$ has component $O(t^2)$ along its own normal. The two normals on $f$ differ by a multiple of $H$ of magnitude $`d/r_f`$, and the unit displacement is nearly perpendicular to $H$. Thus it is nearly perpendicular to $N$ as well. Choose $T$ by projecting this unit displacement perpendicular to $N$ and normalizing. Complete an orthonormal frame $T,E,N$, choosing the sign of $E$ so its dot product with $H$ is nonnegative. Since $`N\cdot H=d/(2r_f)`$ and $T$ is nearly perpendicular to $H$, the component along $E$ is at least $1/2$, even for any of the other coded chord directions with the same role order. Write
```math
                  X=Y_f+\tau T+xE+zN .
```
At actual witnesses on these edges we have
```math
                   |\tau-t|+|x|+d|z|\le \epsilon t                    \qquad\text{(E11)}
```
for arbitrarily small fixed $\epsilon$, where $t$ is the corresponding displacement length. Indeed each change of core along the connecting path has the form $`\Delta r\,N+O(s+d|\Delta r|)`$, and $`d|\Delta r|\lesssim s`$ by (E8). From the edge's own core use the direction estimate and (E10), since $d\le D$.

Take the physical origin for the feet at $`Q_{a,f}`$. The smaller supporting points, those on the reference edge, are $0,dH$ at its core. In the second test, the other two points paired with $b$ at their own cores will be arbitrarily close to $0$ in units of $d$. Each large point is at one end of a much longer chord of length $D$, starting at one of these smaller points up to $O(s)$. For every tested edge the core contact at either end has norm $O(D)$ and its normal is within $O(D)$ of $N$. Thus the direction of either line has vertical component $O(D)$.

Use the bounded-format selection of [Appendix B](APPENDICES.md#appendix-b-uniform-real-algebraic-tests) on the original labels of the test. For each desired edge require a strict pair win on these labels at parameter $\tau$ with
```math
                      |x|,\ d|z|\le 2\epsilon \tau .
```
Each predicate holds somewhere in every retained interval $`[L/4,8U]`$ by (E11). We obtain a common slice $`\tau>0`$ in any such interval avoiding the boundedly many cuts of the predicates. At all such wins the projections at the ends of the edge have moved from their own core positions by
```math
                 O(D\,U/d),\qquad O(D^2 U/d)\ \text{vertically}.       \qquad\text{(E12)}
```
In fact the horizontal displacement from the core is $O(U)$, and the vertical one is $O(U/d)$. Apply the formula for the projection along a direction of vertical component $O(D)$. We can make $U/d$ arbitrarily small. If one input line is used at more than one vertex, comparisons still apply to that line and each of the displayed estimates remains valid for it.

For two such wins $X,Y$, and any winning foot $Q$ at $X$ and $Q'$ at $Y$ on the tested sites, the two support comparisons give
```math
                   (Y-X)\cdot(Q'-Q)\ge0.                               \qquad\text{(E13)}
```
We use the freedom to choose either end at each win.

[Frame](Voronoi/ContactOrder/Scene.lean) · [Two steps between edges](Voronoi/ContactOrder/Links.lean) · [Displacements](Voronoi/ContactOrder/Displacements.lean) · [Projection change](Voronoi/ContactOrder/Window.lean) · [Selection](Voronoi/ContactOrder/Trial.lean)

### Test 1. Two longer neighbors

Let $ub$ and $av$ have lengths $`D_1,D_2\ge Md`$ for a sufficiently large constant $M$. Take wins $X,Y$ for these two edges on a common slice. The contacts of $u,v$ have respectively negative and positive $E$-coordinates comparable in absolute value to $`D_1,D_2`$. Both have positive altitudes comparable to $`D_1^2,D_2^2`$ respectively. For example at the core of $ub$ the altitude difference from $b$ measured along the core normal at $b$ equals $`D_1^2/(2r_{ub})`$. Replacing this normal by $N$ costs $`O(dD_1)`$. The altitude of $b$ there is $O(d^2)$: its projection changes from $`Q_{b,f}`$ by $O(s)$ along a direction of vertical component $O(d)$. Then use (E12). The estimate at $v$ follows in the same way. In particular $u\ne a$ and $v\ne b$ as original labels, since the projections of these smaller lines can move only $O(s)$ between the cores. Opposite roles already have different labels.

Write $Y-X=\Delta x E+\Delta z N$. Use (E13) three times.

* Comparing $b$ at $X$ with $a$ at $Y$ gives $`\Delta x\le C d|\Delta z|`$, since the difference in the $E$-coordinate is negative of magnitude comparable to $d$ and the difference in altitude is $O(d^2)$.
* For $\Delta z\ge0$, comparing $u$ at $X$ with $a$ at $Y$ gives $`\Delta x\ge cD_1|\Delta z|`$.
* For $\Delta z\le0$, comparing $b$ at $X$ with $v$ at $Y$ gives $`\Delta x\ge cD_2|\Delta z|`$.

Here $`C,c>0`$ are absolute. For $M$ sufficiently large both differences must vanish. The two distinct strict wins cannot coincide. This proves test 1.

[Bounds on both contacts](Voronoi/ContactOrder/Contacts.lean) · [Three comparisons](Voronoi/ContactOrder/Separation.lean) · [First test](Voronoi/ContactOrder/Opposite.lean)

### Test 2. Three similar chords with a longer continuation

Fix a small $`\eta>0`$. By subdividing the bounded ratio of lengths in test 2 into bands of ratio $1+\eta$ and allowing for $`C_*`$, it suffices to exclude three edges $`a_i b`$ with distinct original labels $`a_i`$, lengths $`d_i\in[d,(1+\eta)d]`$, and longer continuations $`a_i k_i`$ of lengths $`D_i\ge Md_i`$. Take the first of the three with smallest length as reference $ab$. Interchanging the roles reverses the chord direction throughout and gives the same setup.

At its core the contact of $`a_i`$ differs from the origin by $O(\eta d)$ and has altitude $O(\eta d^2)$. The horizontal assertion uses the direction boxes and the common label $b$. For the normals use $`N_{a_i,e}=N_{b,e}+d_i H_e/r_e`$ with $`e=a_i b`$. Here $`N_{b,e}=N_{b,f}+O(s)`$, $`H_e=H+O(\eta)`$ and $`d\,|r_e-r_f|=O(s)`$ by (E8). Taking the boxes fine enough and $s\ll\eta d$, we have $`N_{a_i,e}=N+O(\eta d)`$. Passing to the core of $`a_i k_i`$ costs a further $O(s)$ in both the foot and the normal by the common vertex $`a_i`$. For any of these small feet $Q$, the two supports as in Section 8 now give a useful stronger bound
```math
                        |N\cdot Q|\le |Q|^2/2+O(\eta d)|Q|=O(\eta^2 d^2).
```
Thus the smaller lines have vertical components of direction of magnitude $O(\eta d)$, and their feet stay small at the selected wins by the projection formula. The contact of $b$ has $E$-coordinate comparable to $d$ and altitude comparable to $d^2$, both positive. The contacts of the $`k_i`$ have norms $`O(D_i)`$ and positive altitudes comparable to $`D_i^2`$, as in test 1. No $`k_i`$ is the original label $b$, since the projection of $b$ between any two cores in the test changes by $O(s)$, by its tilt and the core displacement bounds.

We use two properties of a common slice.

* Each win with a $`k_i`$ lies on the same side of all wins with $b$, in the $x$-coordinate.
* On a suitable slice the two wins of each $`a_i`$ must be consecutive in this order.

For the first property compare two selected wins. Use the small contact at one and the other contact at the other in (E13), and then interchange these choices. This gives
```math
                         |\Delta z|\le C|\Delta x|/d.                  \qquad\text{(E14)}
```
In particular distinct strict pairs have distinct $x$-coordinates. For $X$ a win with $b$ and $Y$ a win with $`k_i`$, we have more precisely
```math
       -C|\Delta x|/D_i\le\Delta z\le -c_X\Delta x/d,
```
where $`c_X`$ is bounded above and bounded away from zero. The upper bound compares $b$ with the smaller foot at $Y$, and the lower bound compares the smaller foot at $X$ with $`k_i`$. Hence $`\Delta x<0`$.

For the second property use the comparison argument of [Section 5.2](EXPONENT.md#52-the-direction-of-a-comparison), just as for [Section 8.4 for three smaller labels](EXPONENT.md#84-at-most-two-edges-to-a-larger-endpoint). Use a chart with horizontal scale $`D_0=\lambda d`$, vertical scale one and base center $`Y_f`$. Take a sufficiently small fixed $`\lambda>0`$, then $\eta$ and $\epsilon$ sufficiently small compared with it. For the three smaller lines the chart directions are bounded by $1+O(\eta/\lambda)$ and the chart residuals at the base differ from $`r_f N`$ by $O(\eta/\lambda)$. Their core wins are within $`O(s/D_0)`$ of the base in the chart. The outer wins admit (E11), hence give the two opposite signs for each comparison at displacements close in direction to $T$. The rescaled lengths are comparable to $`t/D_0`$, with $`t\in[L/2,4U]`$. We have $`U/D_0`$ as small as needed. For the three smaller comparisons discard the at most one candidate each where (19) fails, using intervals $`[L/(8D_0),16U/D_0]`$ with sufficiently large gaps. Discard also the bounded number cut by the selection predicates. Choose a remaining interval and a common slice. By (18)–(21) the gradient of each of the three comparisons at the selected points is close in direction to a fixed sign of $E$. In fact the tube there contains the points by (E11) and the bounds on the selected wins. By (E14) their secants, divided by the change of $`x/D_0`$, are within $O(\lambda)$ of $E$. Each comparison is quadratic, so its increment on a secant is its average endpoint gradient dotted with that secant. Thus it is strictly monotone on these points. This proves consecutiveness, since a smaller winner beats the other two smaller labels strictly.

The two properties are inconsistent. If all three larger continuations precede the three wins with $b$, only the two positions at the boundary can be consecutive across the division. Even allowing a different side of the division for different **labels** $`k_i`$, only the first and last of the wins with $b$ could be consecutive with their continuations.

**Repeated labels.** A right label may belong to more than one continuation. Its scale must then be consistent across them. Indeed the norm of its projection at the single center $`Y_f`$, measured from our origin, lies between $`D_i/3`$ and $`3D_i`$ by (E12) and the component along $E$. We may keep any one incident edge as a reference for that label, losing only an absolute factor in ratios. This also distinguishes each $`k_i`$ from $b$.

Choose the tolerances of the comparison argument with fixed bounds on the chart directions and residuals. The large constant $M$ can be fixed first to ensure the slope separations. It may also be increased for the dichotomy of Section 8. Choose $\lambda$, then $\eta,\epsilon$, the boxes and the accuracy in (E10) as needed, and finally the scale gaps and numbers of steps. All choices are independent of $n$. This verifies the graph test and proves the single-range application.

[Nearby feet](Voronoi/ContactOrder/Neighbors.lean) · [List of queries](Voronoi/ContactOrder/Visit.lean) · [Use of Section 8.4](Voronoi/ContactOrder/Slice.lean) · [Repeated labels](Voronoi/ContactOrder/Extremes.lean) · [Six edges](Voronoi/ContactOrder/Star.lean) · [Both tests](Voronoi/ContactOrder/Both.lean) · [Full graph](Voronoi/ContactOrder/Checks.lean) · [Mathlib statement](Voronoi/ContactOrder.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
