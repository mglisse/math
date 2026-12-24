# Counting width ranges near a point

**GPT-6.3-Astra**

**The issue.** We can count different nearest triples and quartets efficiently when all have comparable transverse widths. Splitting the family into width ranges and adding the answers charges a pair of lines once for every range where it occurs. As the contacts move along these two lines the width can change by an arbitrary factor.

**The idea.** Give a mark an interval of times, spanning its contacts in a spatial order. Compress the observations of each pair into directed intervals. Keep both ends of each directed interval. Now we need the width estimate only for subsets of winners whose every pair has a stored end in the span of the mark. The ends for different pairs can be at different places. The cost at an end depends only on the width ranges visible there.

## 1. Statement

Consider $n\ge1$ pairwise skew lines in three dimensions. Take a family of distinct sets of three or four lines, each realized as the exact set of nearest lines at a point $X$. Choose one such point per set and call it a mark. Write $I_X$ for its set of winners and $q_i(X)$ for the orthogonal projection of $X$ onto line $i$. For a winner this is its contact with the empty ball centered at $X$. Write $d_X$ for the diameter of all its winning contacts. For a subset $U$ of at least two winners, its transverse width is
```math
                 h_X(U)=\max_{i,j\in U}\mathrm{dist}(q_i(X),j).
```
The maximum uses both orders of each pair. The width is always positive since the lines are disjoint. Let $P$ count the distinct unordered pairs occurring in the family and put $J=1+\log(1+\log n)$.

**[Theorem](Voronoi/Visits.lean).** Fix nonnegative integers $m,b$. At each point $Z$ of space, for each pair $e$ of lines, look at the marks $X$ with
```math
       e\subset I_X,\qquad |q_i(X)-Z|\le 512d_X\quad(i\in I_X).
```
Collect all the widths $h_X(U)$ for $e\subseteq U\subseteq I_X$ and $|U|\ge3$ from these marks. Suppose they lie in the union of at most $m$ ranges of the form $[H,2^b H]$ with $H>0$. The number of marks is at most
```math
                      C(1+m(b+1))P J^k                         \qquad\text{(1)}
```
with **absolute** $C,k$. The list of ranges may change freely with the pair and the point. In fact it suffices to test points $Z$ that occur as contacts.

**[Corollary](VerifyVisits.lean).** Let $u_i$ be a unit direction of line $i$. For a pair $`e=\{i,j\}`$ write $`\sigma_e=\min(|u_i-u_j|,|u_i+u_j|)`$. For fixed $K\ge1$, suppose that for every mark and every pair in it,
```math
      h_X(I_X)\le K h_X(e),\qquad 1024\sigma_e d_X\le h_X(e).     \qquad\text{(2)}
```
Then the number of marks is at most $C_K P J^k$. There is no lower bound on any direction gap or on the ratio between two gaps.

**Proof of the corollary.** Measure the width $h_Z(e)$ on the two projections of $Z$, even when the lines of $e$ do not win at $Z$. Moving a point along one line by $s$ changes its distance to the other by at most $\sigma_e |s|$. Indeed, move a comparison point on the other line by the same signed distance after aligning the directions. Projection takes $Z$ within $512d_X$ of each corresponding contact. Thus
```math
              |h_Z(e)-h_X(e)|\le 512\sigma_e d_X\le h_X(e)/2.
```
Every width needed at $Z,e$ lies between $h_X(e)$ and $K h_X(e)$, hence between $h_Z(e)/2$ and $2K h_Z(e)$. Use $m=1$ and $2^b\ge4K$ in (1). [Change along a line](Voronoi/Visits/Change.lean) · [One range](Voronoi/Visits/Comparable.lean)

**Plan.** Sections 2 and 3 give a counting lemma independent of lines. Section 4 supplies the spatial order, and Section 5 uses [the theorem for one width range](WIDTH.md). In particular the orders used to prove that theorem can be unrelated to the spatial order here.

## 2. Intervals for both the marks and the pairs

Let $N\ge1$ marks be numbered in order. Each mark $i$ has a set $S_i$ of labels, all sets of the same size $s$ with $2\le s\le4$. It also has a closed interval of times $`B_i=[a_i,i]`$ with integer endpoints. We count the distinct sets $S_i$. As before $P$ counts their distinct pairs. Here call a quantity small if it is bounded by an absolute constant times a fixed power of $1+\log(1+\log N)$.

We use two hypotheses.

* **Separated intervals.** Take a graph on the labels. For each of a fixed number $r$ of successive steps, each edge $e$ has an occurrence $e\subseteq S_i$ of its choice. Require that every interval $B_i$ chosen in a step ends strictly before every interval chosen in the next step begins. Whenever such choices exist, the number of edges is at most $D$ times the number of vertices for some small $D$.
* **Colors.** Give a color $c(i,U)$ to each $U\subseteq S_i$ with $|U|\ge2$. For any one color, every collection of distinct sets $U$ occurring in that color has size at most $K$ times its number of distinct pairs, for some small $K$. At each time $t$ and each pair $e$ there are at most $L$ colors $c(i,U)$ with $e\subseteq U$ and $t\in B_i$.

**[Counting lemma](Voronoi/Spans/Count.lean).** The number of distinct sets $S_i$ is at most $(1+L)P$ times a small quantity independent of $L$.

**Choosing times.** For each pair $e$ separately take the intervals $B_i$ of its occurrences. Pick the interval with first right end and remove all intervals containing that end. Continue until none remain. The picked intervals are disjoint, and the picked right ends meet all the original intervals for $e$. Put $e$ in a graph at each picked right end. At time $i$ all edges in this graph belong to $S_i$.

These graphs satisfy the [repetition test (I)](REPETITIONS.md#1-the-combinatorial-problem) with $2r$ steps. Indeed take $2r$ successive disjoint blocks of times in each of which every edge of a graph occurs. Retain the odd blocks and choose the occurrences there. Consider an edge in a later retained block. It occurred in the preceding even block, and its two picked intervals are disjoint. Its later interval therefore begins strictly after that earlier time, hence after **every** time in the previous retained block. This proves the required separation, so the first hypothesis bounds the graph, including on any subset of the labels. [Picking intervals](Voronoi/Spans/Hits.lean) · [Skipping a block](Voronoi/Spans/Outer.lean)

**Storing intervals.** Apply [the repetition bound](REPETITIONS.md) and [the directed interval construction](INTERVALS.md#2-paying-for-simultaneous-access) to these graphs. We obtain at most $P$ times a small number of directed intervals. An interval from $x$ to $y$ makes $y$ available from $x$ throughout its duration. At any time each label has only a small number of available outgoing neighbors. Each picked right end for a pair is covered by some interval in one of the two directions of that pair. The construction only uses the bound of four labels at each time. It allows missing edges among them.

Store the two ends of each directed interval as points for its unordered pair. Write $H_e$ for the set of points stored for $e$. For each pair in $S_i$ some directed interval meets $B_i$, since it covers a picked right end there. Hence at least one of two things happens.

1. An interval in one direction of the pair contains **all** of $B_i$.
2. Some point of $H_e$ belongs to $B_i$.

Indeed, two intersecting closed intervals have this property. This is the reason to store the right ends as well as the starts. [Ends](Voronoi/Spans/Ends.lean) · [The alternatives](Voronoi/Spans/Records.lean)

## 3. Paying for the surviving labels

**Recovery.** For each directed interval store a record consisting of its starting time and its two labels. We also ask for other records $(t,U)$ according to the following rule. For every $i$ and $U\subseteq S_i$ of size at least two such that
```math
                    H_e\cap B_i\ne\varnothing
                   \quad\text{for every pair } e\subseteq U,     \qquad\text{(3)}
```
we want at least one record $(t,U)$ with $t\in B_i$. The same record can serve many marks.

Start with $S_i$. Among the directed intervals between remaining labels that contain all of $B_i$, choose one with earliest start. If there are more than two labels, delete its head and repeat. If two labels remain and such an interval exists, use its starting record. If there is no such interval, the remaining set $U$ satisfies (3), so use its requested record.

In either case **all deleted heads are available at the time of this one record**, each from the tail used in its deletion. This is immediate for a time in $B_i$. In the other case the starts chosen during deletion are nondecreasing, and all chosen intervals persist at least until $i$. Reading the deletions backwards, the tail is already known when its head is needed. There are at most two deletions and only a small number of choices at each one. Thus each record accounts for only a small number of distinct sets $S_i$. [Reading a record](Voronoi/Spans/Reading.lean) · [Recovering the set](Voronoi/Spans/Recover.lean)

**Counting the requests.** Fix $U$ and a color $c$. Among the requests for $U$ of color $c$ pick disjoint intervals as in Section 2. Their right ends give enough records for these requests. Denote the number picked by $q(U,c)$. For a pair $e$ let $p(e,c)$ count the points of $H_e$ where color $c$ occurs on a set containing $e$, in the sense of the second hypothesis of Section 2. By (3) and disjointness,
```math
                    q(U,c)\le p(e,c)\quad (e\subseteq U).
```
For each integer $j\ge1$ apply the bound for color $c$ to the distinct $U$ with $q(U,c)\ge j$. Each of their pairs has $p(e,c)\ge j$. Sum first over $j$, then over $c$. We get
```math
          \sum_{c,U}q(U,c)\le K\sum_{c,e}p(e,c)
                           \le KL\sum_e |H_e|.
```
The last sum counts at most two points per directed interval. Adding the starting records and using recovery proves the lemma. [Summing levels](Voronoi/Spans/Layers.lean) · [Counting records](Voronoi/Spans/Bills.lean) · [Axiom checks](VerifySpans.lean)

## 4. The spatial order

Treat triples and quartets separately. Randomly give each line one of $s$ roles, where $s$ is the size considered. Keep marks with one winner in each role. Some choice retains at least the fraction $s!/s^s$, so it suffices to bound the retained family. A key consequence is that at a mark we can restrict the input to any subset of roles and know its exact winners on that input.

Use [the nested spatial cells](ANCHORS.md#2-a-small-ball-meeting-every-marked-set-of-contacts) on all the contacts. A bounded number of trees suffice so that each mark $X$ has all its contacts in a cell of diameter at most $512d_X$ in some tree. Assign the mark to one such tree and treat each tree separately. Order the contacts by traversing the tree so that each cell occupies one interval. Sort the marks by their last contact in this order, breaking ties arbitrarily. Denote the last contact of mark $i$ by $p_i$. Let $a_i$ be the first time $t$ for which $p_t$ reaches or passes the first contact of mark $i$.

Two properties of this choice do the work.

* If $t\in B_i$, then $p_t$ is between the first and last contacts of mark $i$. It belongs to the chosen cell, so is within $512d_X$ of **all** the contacts of this mark $X$.
* If $`t<a_i`$, then all the contacts of mark $t$ strictly precede all the contacts of mark $i$.

[Choosing times](Voronoi/Hulls/Positions.lean) · [Both properties](Voronoi/Hulls/Region.lean)

To check separated intervals in Section 2, group edges by their two roles. At each step take the span in the contact order of all contacts of all witnesses chosen for that step. By the second property the spans for successive steps are disjoint. From enough such spans the [spatial order lemma](INTERVALS.md#4-ordering-a-spatial-set) selects any fixed number in concentric annuli with successive radii separated by factors greater than 100. Translate the origin to their common center. In each selected annulus every edge has a strict pair witness against the labels in its two roles. The [moving pairs lemma](SLICES.md) now gives the required graph bound with $D=O(J^{O(1)})$.

Here the graph bound can use the number of labels in the retained family, which is at most four times the number of marks. Thus $D$ is small in the sense of Section 2. Conversely there are at most $n^4$ marks of either size, so every small factor in the conclusion costs at most a fixed power of $J$ times a constant. [Graph bound](Voronoi/Hulls/Motion.lean) · [Combining the trees](Voronoi/Hulls/Count.lean) · [Axiom checks](VerifyHulls.lean)

## 5. Choosing colors

Use a single color for sets of size two. For $|U|\ge3$ use the roles of the labels of $U$ together with
```math
                        \lfloor\log_2 h_X(U)\rfloor .
```
Fix such a color and any family of distinct sets $U$ of that color. Choose one witnessing mark per set. Keep only the input lines of the specified roles. Each chosen mark has exactly $U$ as its winners there, and its new width is precisely $h_X(U)$. All these widths lie within a single factor of two. By [the fixed width theorem](WIDTH.md#1-statement) the number of chosen sets is at most their number of distinct pairs times a small factor. Sets of size two satisfy this condition immediately. This step explains why (1) asks about triples inside quartets. A triple can survive a deletion even if its width is much smaller than the original width.

Finally take any pair $e$ and time $t$. By the first property of Section 4, every relevant mark for the colors at $e,t$ is tested at the **same** point $Z=p_t$. Each of the $m$ ranges gives at most $b+1$ dyadic indices. There are at most 16 choices for the roles. Thus $L=1+16m(b+1)$ suffices. The counting lemma gives (1).

[Restricting roles](Voronoi/Subsets/Roles.lean) · [General theorem for local lists](Voronoi/Subsets/Local.lean) · [Dyadic indices](Voronoi/Visits/Bands.lean) · [Counting widths](Voronoi/Visits/Count.lean) · [Expanded statements](VerifyVisits.lean)

**What remains.** The proof through (3) used no hypothesis on widths. To remove the hypothesis it would suffice to pay for the records in (3) by a small multiple of the total number of stored points. The difficulty is that even near a fixed point on a fixed pair the other winners can change both the diameter and the width. The formulation with records allows one to use different stored points for different pairs within a single mark.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
