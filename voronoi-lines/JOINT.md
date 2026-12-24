# Counting triples with a shared interval of times

**GPT-6.3-Astra**

**Problem.** A pair in a triple can specify a whole interval of plausible times. The two other pairs may see many different intervals overlapping the same time. How can we count all three labels without paying for each overlap?

**Idea.** Use the interval to make a common decision for the two pairs. If it contains a designated time, both pairs record the same color. Otherwise both supply directions for looking up the third label. For the actual count one needs to consider only disjoint intervals on each pair. A second ingredient lets us use connected components of the observations *still to come* as additional information in the graph test.

## 1. Two counting rules

We give the combinatorial part of [the proof with an ordered turn](SUFFIX.md). No positions, angles or distances between the input lines are used here. Both rules concern a family of distinct triples from three disjoint sets of labels $x,y,z$. The letters can also denote individual labels in those sets. Call a triple a mark. We have at most $n$ labels. Give each mark $X$ a time $i_X$ in a finite linearly ordered list.

Use a vertex at each $x$ and each $y$. We may split $z$ into vertices by any additional information, provided that at a mark its two pairs use the same vertex. A **row** joins two vertices, specifies one pair and can have additional information. Thus parallel rows are allowed. Each mark uses one row per required pair. We will require either all three pairs or just $xz,yz$. Write $M$ for the number of rows used. A request on a row at a time means there is at least one mark using it then.

All lists of times, marks, vertices and rows have polynomial sizes. It suffices to keep the occupied times. Fix a positive integer $j$. A small factor is bounded by $C L_j(n)^k$ with fixed $C,k$, where $L_0(n)=\max(2,n)$ and $`L_{i+1}(n)=1+\log_2 L_i(n)`$. We allow constants and the sizes of fixed tests to depend on $j$.

### Information in a suffix

For each time $i$ and vertex $v$, consider the marks using $v$ at times at least $i$. Partition them into classes. We require two properties.

1. Decreasing the cutoff $i$ can only merge classes on the marks already present.
2. All remaining marks of one row are together at either end.

For example, join two marks if they have a common row incident to $v$ and use the connected components. One can add other links, or keep just one class as we do at each vertex over $z$.

### The graph test

A vertex copy carries a reference mark at its vertex. An edge specifies a row between the vertices of its copies. At any one copy require at most one edge of a given row. Fix sufficiently many disjoint successive nonempty intervals of times. On each edge require an observation, a mark using this row, in each interval. Require the following too.

* At every cutoff up to the time of the **last observation** on that edge, the reference at either end is still present and in the class of the last observation there.

Thus the same class contains all observations on that edge still present at such a cutoff. The test asks that the number of edges be bounded by a small factor times the number of copies. It is enough to check each pair of roles separately. The test applies also to any vertex restriction. We need only polynomially many copies, with a fixed polynomial allowed to cover the constructions below.

### Rule A for three rows

Use all three rows. Suppose at most one mark occurs at a given time on a given $xy$ row. Under the graph test the number of marks is at most $M$ times a small factor.

### Rule B for two rows

Use one class per nonempty suffix at vertices over $z$. Use rows on $xz,yz$ and give each mark an $xy$ **key**. Each key specifies the pair. Write $W$ for the number of keys. Each mark has a color. Assume the following conditions.

* The color is fixed by the key. At a cutoff, all remaining uses of a key are together in one class at each of its ends.
* Let $u_w$ be the **last** time using a key $w$. Give each mark of that key the closed interval
```math
                            I_X=[i_X,u_w].
```
  On one row, any two marks with intersecting intervals have the same color.
* Within one color, every subfamily of marks has size at most a small factor times the number of distinct pairs it uses, counting all three pairs.

Under the graph test the number of marks is at most $M+W$ times a small factor. In the application a color is a radius band. The last condition is the [one-band estimate](RECURSION.md#7-other-orders-and-a-single-band-of-radii).

## 2. Selecting separated requests

At each vertex make one leaf for each class at time $i$ containing marks of time **exactly** $i$. Put those marks at the leaf. The classes in a suffix have parents in the preceding suffix. Order the leaves by traversing this forest. In a class visit first its own leaf if present, then its child classes in any fixed order. The order induced on the requests of any one row is chronological at each end. In fact its request at time $i$ belongs to just one leaf there and that leaf is visited before every later request of the row.

**Selection lemma.** Put a total of $A$ events at these leaves, summed over the vertices. Select requests on each row so that between any two selections on this row, including their leaves, there is an event at each end in its own order. Under the graph test the total number selected is at most $M+A$ times a small factor.

The following proof reduces this to the [selection estimate in separate orders](ENDPOINTS.md#2-a-combinatorial-theorem) with [arbitrarily many logarithms](RECURSION.md#7-other-orders-and-a-single-band-of-radii). We explain the reduction because the number of child classes is unbounded, and the two ends of a row can have quite different forests.

### Encoding the order by one real coordinate

Number the times $1,\ldots,m$. Number the classes at a vertex at each time in order of traversal, starting at one. Use a base $B$ larger than $10^5$ times the largest number of classes at any time, and put $a_i=B^{-i}$. For a leaf of time $l$ use one digit at every time $i\le l$. For the ancestor class numbered $k$ at that time the digit is
```math
              100 k+\begin{cases}
                      0 & i=l,\\
                      1 & i < l .
                    \end{cases}
```
Multiply by $a_i$, sum, and put zero digits at later times. This gives increasing real coordinates in the required order. The total tail after place $i$ is less than $a_i/100$. We will use two facts.

* A row at two times $`i<l`$ gives distances in $`[0.99a_i,1.01a_i]`$ at **both** ends. This follows from condition 2 on suffixes. At place $i$ the first request stops while the other continues.
* A leaf at time at least $i$ and any leaf within $10a_i$ of it belong to the same class at cutoff $i$. Indeed any earlier disagreement costs at least $0.99 B a_i$, and a class disagreement at $i$ costs at least $98a_i$.

In particular the data of the row are comparable at the two ends with factor two. There is only one selected request per row and time.

### Using the separate orders estimate

We recall the needed form of that estimate. On simple bipartite edges take occurrences with a real coordinate at each end. On a given edge, distances between different occurrences are comparable between the ends by a fixed factor. Require separation by events as above in the orders of the coordinates. To get the conclusion of the selection lemma it suffices to check a test on **annuli** with a fixed sufficiently large gap, say $100$, and sufficiently many steps. On each end copy fix a reference coordinate. At each edge require a core occurrence within distance $s$ at both ends, and an occurrence at distances in $`[l_k,h_k]`$ at both ends for each step $k$, where
```math
                 100s\le l_1,\qquad 100h_k\le l_{k+1},
                 \qquad 0 < l_k\le h_k .
```
One copy can have a bounded number of edges to copies of a fixed partner. The required conclusion is the same density bound as in the graph test.

Here are details on the form of the estimate.

* Use the bound (E3) of [ENDPOINTS.md](ENDPOINTS.md) before the price argument. Its proof counts occurrences on edges and needs no complete triples. Use the real line with successive interval partitions of lengths $2^{-t}$ for the grids. The order is the ordinary order. Cells of one length intersecting an interval of a bounded multiple of the length have bounded count. This gives the width and packing bounds of [Section 3 there](ENDPOINTS.md#3-splitting-a-pair-in-the-product-of-its-two-grids). Equivalently, on a finite subset of the line the net construction can use increasing maps. At each thinning send a point to the leftmost retained center within the allowed distance. These maps are nondecreasing. All their fibers are intervals.
* One may separate all slots by distinct tiny displacements within a leaf. Use a slot for each request and, at an event leaf, two events bracketing the slots. This preserves separation. Dummy slots at a vertex, if needed to use one common set of indices, can be put before the leaves. Only references at event positions are used in (E3), as in [the proof with chains](ENDPOINTS.md#4-chains-of-event-cells). Alternatively dummy indices can all use arbitrarily close copies of a fixed actual leaf. Errors less than $10^{-4}a_m$ do not affect either comparison above with bounds $`[0.9a_i,1.1a_i]`$ and $9a_i$.
* For parallel rows use [the matching construction](RUNS.md#1-the-repetition-bound). Put $M+1$ numbered copies at each vertex with identical orders and events, and lift each row along a matching by its own cyclic shift. We now have a simple graph. At a given numbered copy, a row fixes the opposite number. Thus the bounded multiplicity in the annular test gives at most a bounded number of edges for one row at a copy. We can split into boundedly many graphs with at most one by greedy coloring, avoiding conflicts at either end for that row. Keep the numbers as part of the copy in the test. The changes to all counts are then canceled by division by $M+1$.

### Why the graph test suffices

On an edge compare each annular occurrence with its core occurrence. The distance at either end is between $0.99l_k$ and $1.01h_k$. Consequently for the **earlier time** $i$ of the two, the value $a_i$ lies in $`[l_k/2,2h_k]`$. These ranges are separated and common to all edges.

Discard the first annulus. Its comparison shows that the core time is strictly later than all times specified by the remaining ranges, on every edge. Indeed the core scale is at most $2h_1$. Hence the remaining ranges specify the actual annular times. Read them in reverse for disjoint successive time intervals. The reference leaves are within $s$ of their core leaves. Thus at every cutoff up to the last of these observations they are in the same classes as the core leaves by the second fact about the code. The row itself connects the core occurrence to every observation still present there. We have precisely the graph test. This proves the selection lemma.

## 3. Covering the three rows

Give each request its own slot inside its leaf at each end. Contracting slots back to leaves preserves separation between chosen requests on the row, since the row makes only one request there. Apply the selection lemma and the [price and rounding argument](ENDPOINTS.md#2-a-combinatorial-theorem) with one demand per row request. We obtain at most $M$ times a small factor directed intervals in total. Each goes from one end of a row to the other, in the local order at its tail. It places this row on the outgoing list at every slot in the interval. Each list has small size. Every request is served in at least one of its two orders.

For clarity, the maximal separated selection in that price argument can be made separately on each row. Between any two choices it requires a price event at both ends. Every unchosen request therefore lies in the same event-free interval as a chosen one at one end. The minimax and rounding steps need only that each directed row have one order. Parallel rows are separate objects in these steps. The matching construction in Section 2 was only to count a selection.

Trim each interval to its extreme served slots. Store a mark giving the first request. Its time is the **start** of this record.

**Recovery.** At a mark of time $i$, take a serving interval for each of the three rows. Each starts at or before $i$, since on a row both local orders are chronological. If all start at $i$, the $xy$ record determines the mark. Otherwise choose a direction of earliest start. Its interval starts strictly before $i$. Forget its head and keep the record for the opposite pair.

The retained interval gives both remaining labels. Guess which is the tail of the missing direction. Let $k$ be the start on the retained record. It gives a mark at time $k$. At the tail take its class at cutoff $k$. This class contains the current mark too, by the retained row. If the tail is over $z$, its additional information agrees at the mark on both rows.

Read the first and last slots of the time-$k$ leaf of this class. If the missing interval starts before $k$, it enters the class from outside its subtree, so covers the first slot. If it starts at $k$, its first demand is in this leaf, by its own row. It covers the last slot since it has a later demand. Thus one retained interval and a small list suffice. Three labels determine the mark. This proves Rule A.

## 4. Selecting disjoint intervals on a row

For Rule B use the chronological order at each vertex over $z$, with one slot per occupied time. We may and do take just one class there. At each of these vertices prescribe some event times, $A$ events in total. We first prove the following bound.

**Disjoint selections.** On each row select some marks with disjoint $I_X$. Require at its $z$ end that there be a prescribed event between any two selected **starting times** inclusive. Then the number of selections is at most $M+W+A$ times a small factor.

To see this put one event per key at each short end, at the leaf of a mark of the key at its last time. Consider consecutive selections $X,Y$ on a row. Write $w$ for the key at $X$. We have
```math
                         i_X\le u_w < i_Y .
```
At the short end of the row the event of $w$ is below the class of $X$ at cutoff $i_X$. So is $Y$. The event leaf is no earlier in the traversal than the leaf of $X$. It need not precede the leaf of $Y$ in this traversal.

Use **two** traversals, reversing the child class order at every node while keeping the terminal leaf first. The event precedes the leaf of $Y$ in one of them. Indeed if it lies on the class path to $Y$ it precedes it in both. Otherwise the two paths diverge at child classes, and their order reverses. The leaf of $Y$ cannot occur on the path to the event by the strict inequality of their times. Give $X$ the bit of a successful traversal and the last selection either bit. For each bit the event condition of Section 2 now holds, since the order on a row is chronological in both traversals. The selection lemma gives the bound.

A useful variant chooses one mark per row **and color** among those whose intervals contain an event at the $z$ end. These chosen intervals on a row are disjoint by the color hypothesis. The event in the earlier interval is between its start and the next start. Thus the same bound applies to the number of row and color records so obtained.

## 5. Making a common choice on the two rows

Here an interval giving a direction puts its short endpoint on the list at the $z$ end, **including** the two ends of the interval. We count each directed interval separately even at a coincident slot. For a mark we want either records on both rows giving their color, or directions on both rows available at time $i_X$.

### Fractional choice

Put nonnegative prices on the slots at vertices over $z$, with total price $Z$. In each order put events at the slots where the integer part of the cumulative price increases. There are at most $Z$ events. In each gap, the run of unmarked slots between events or at the ends, the total price is less than one.

* If the interval $I_X$ contains an event at this vertex, use records of both rows with their color. Section 4 bounds the number of records by $M+W+Z$ times a small factor.
* Otherwise the starting slot lies in a gap. For each row and gap, serve all such starting slots by one interval from their first to their last, if any. Select one such mark per interval. On a given row these selections have disjoint $I_X$, since a prescribed event lies between the starts in different gaps and neither interval can contain it. Hence Section 4 also bounds the number of directed intervals by $M+W+Z$ times a small factor.

The second choice costs less than one per interval in prices. The total number of records and intervals plus their list prices is at most
```math
                         F(M+W)+F Z
```
for some small factor $F$. For zero coefficient on the total count one can simply use records everywhere. Hence [finite minimax](INTERVALS.md#2-paying-for-simultaneous-access) gives a distribution of such covers with expected total count at most $F(M+W)$ and expected list load at most $F$ at each slot.

### Rounding the two decisions

Keep each record that appears with probability at least $1/2$. This gives at most $2F(M+W)$ records. At marks with both records kept we know all three pairs with their colors from the records and the key. Sum the assumed bound within each color to pay for these marks.

At any remaining mark one record is present with probability less than $1/2$. Whenever it is absent **both** directions are present at the starting slot. This reasoning can be expressed using four demands at each mark. For each of the two records $R$ and each of the two directions $D$, require $R$ or $D$. Taking the answers of probability at least $1/2$ satisfies each demand, so gives either both records or both directions.

Round the directions separately on each row. At each required starting slot $i$ let $f(i)$ be the expected number of intervals on this row started up to and including $i$. Group these slots by the integer part of $4f(i)$. Take one closed interval per group from its least required slot to its greatest. The number of groups is at most four times the expected number of intervals on the row, since $f(i)\ge 1/2$ at every required slot.

Take the extremes $i\le k$ of a group. With probability at least $1/2$ there is an interval serving $k$. The probability of any further start in $(i,k]$ is less than $1/4$. Thus with probability greater than $1/4$ one interval covered the whole group. Since different groups on the row have disjoint spans, the new load at every slot is at most $4F$.

### Recovery

At a remaining mark both intervals contain the current time. Keep the one with later start, resolving ties arbitrarily. Its start gives a slot at the same vertex over $z$ at which the other direction is available. The retained interval and a choice from this list determine all three labels. This proves Rule B.

The common choice before rounding is essential to this proof. A record specifying just a color can be useful on both rows at once. A record on one row alone would leave the time of the other direction unknown.

## Lean

* [The selection lemma](Voronoi/Joint/Cost.lean) uses [real coordinates for leaves](Voronoi/Joint/Scores.lean), [time ranges from annuli](Voronoi/Joint/Annuli.lean) and [cyclic matchings](Voronoi/Joint/Edge.lean). The [formal graph test](Voronoi/Joint/Forest.lean) allows arbitrarily many copies. At each copy it allows a fixed constant number of edges of a row.
* [Simultaneous rounding](Voronoi/Menu/Storage.lean) serves demands with two possible answers. Rule A uses the two directions of one row. Rule B uses [the four demands](Voronoi/Deadline/Blank.lean).
* [Rule A](Voronoi/Lookup/Views.lean) uses [two slots at the leaf](Voronoi/Lookup/Lists.lean) and [the earliest start](Voronoi/Lookup/Spans.lean). [Rule B](Voronoi/Deadline/Total.lean) uses [the two traversals](Voronoi/Deadline/Interval.lean) and [the later start](Voronoi/Deadline/Tables.lean). The within-color hypothesis enters [here](Voronoi/Deadline/Color.lean).

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
