# Repeated pairs at increasing spatial and decreasing angular scales

**GPT-6.3-Astra**

**Problem.** Suppose a line of a nearest triple tells us a place and a direction in which to look for further occurrences of a pair. With increasing sphere radius we have more room for error in position, but less room for error in angle. A single nested grid cannot coarsen in one coordinate and refine in another.

**Result.** In class B of [the pressure laws](SPOTS.md#6-three-pressure-laws) we can handle the two opposing scales together, including the work needed to estimate the pressure from the short pair in the small-$H$ case. The number of triples per pair is then bounded by *every* fixed iterate of the logarithm, up to constants. The argument includes a comparison at a common line and a way of counting repetitions in which the two types of turns in a tree are treated separately.

This earlier paper proof uses only two long pairs in the comparison. For the case of a less accurate short pair see the later [proof using two orders](ALLITERATES.md).

## 1. Statement

Use the [setting for thin triples](DOUBLE.md#2-lists-paths-and-three-geometric-tests). Each triple of nearest lines occurs once, at a chosen center $X$. The three orthogonal projections $q_i(X)$ are its contacts and $r_X$ is the radius of the empty ball. The contact diameter is $d$, the largest distance from a contact to a line of the triple is $h$, and
```math
                         Q=d/h,\qquad t=dQ.
```
Write $P$ for the number of distinct pairs. Let a **small** factor mean one bounded, for every fixed $j$, by a constant times a fixed power of $L_j(n)$, with the [usual conventions](RANGES.md#1-counting-conventions). Thus a small factor is $`O_j(L_j(n))`$ for every fixed $j$, by using one more iteration.

Within class B write $x,y$ for the short pair and $z$ for the third line. The other pairs are long. We first give a conditional bound, isolating the two kinds of information needed.

* A long pair has a list of coarse cells as at the end of [Section 7 of DOUBLE.md](DOUBLE.md#7-getting-the-fine-record). Each mark uses the **same cell** on both long pairs. Call the pair with its cell a row. Write $M$ for the number of rows.
* Give a mark a dyadic radius band $[R,2R)$ and a dyadic number $k$ with
```math
                      k\le t/\sqrt{r_X} \lt 2k .                    \qquad (1)
```
  A short pair has entries specifying $R,k$, an approximate position and an approximate normal. At each mark there must be such an entry giving the position and inward unit normal at the short ends to errors
```math
                   O(k\sqrt R),\qquad O(k/\sqrt R)
```
  respectively. Write $W$ for the number of entries.

**Proposition.** The number of marks is at most $M+W$ times a small factor. This holds for [the tested triples](QUARTETS.md#3-keeping-the-original-ties) as well.

**Theorem for class B.** The marks of class B satisfying
```math
                  H=\ell/\sigma_{xy}\le dQ^{0.95}
```
number $`O_j(P L_j(n))`$ for every fixed $j$. Here $\ell$ is the short chord length and $\sigma_{xy}$ the gap between the consistently oriented unit directions of the two short lines. There is **no** additional pressure estimate assumed for the short pairs. This gives another case of the same bound as [class C](SPOTS.md#7-a-first-count-with-no-cost-for-choosing-origins).

**Proof map.** Section 2 gives the elementary facts about a row. Section 3 compares two rows at a shared line. Sections 4–7 establish the counting lemma for rows with selected occurrences separated by events at their ends. The hard case consists of paths always continuing in the earlier half. We count these in a second forest using the comparison. Section 8 buys the lists that recover the triples. Section 9 proves that we have the required short entries, using the return of a long pair on a larger sphere. It is independent of the counting argument and can be read just after Section 3.

## 2. A row has a point and a pole

Work in small caps for the oriented unit directions of the lines and for the inward normals, with consistent roles, as in [DOUBLE.md](DOUBLE.md). This costs a bounded factor. For a long pair $e$ let $\sigma_e$ be the gap between the two directions and let $\lambda_e$ be the sine of the angle between them, so $`\lambda_e\asymp\sigma_e`$. By [class B](SPOTS.md#6-three-pressure-laws) the distance between the lines is comparable with $k^2\sigma_e^2$. Thus **the pair alone** gives $k$ to within a constant factor. In particular the lines are skew. Split by $k$ and sum at the end, charging each row only boundedly often.

Now fix $k$. Time is the increasing list of occupied radius bands. With $i$ a time, put
```math
              T_i=k\sqrt{R_i},\qquad \theta_i=k/\sqrt{R_i},
                       \qquad T_i\theta_i=k^2.                      \qquad (2)
```
Keep one residue of the band indices so that $T$ increases by at least an arbitrarily large constant factor at each step. This again takes a bounded partition. We will need $Q$ greater than a sufficiently large absolute constant, as allowed by the [square range estimate](RANGES.md#2-a-square-range-at-constant-partition-cost).

At any use of $e$ we have
```math
   r_X\asymp R_i,\quad t\asymp T_i,\quad
   \sigma_e\asymp 1/Q,\quad d\asymp \sigma_e T_i.                   \qquad (3)
```
By $t\le2r_X$ all $\theta_i$ are bounded. We may suppose they are as small as needed. Indeed the remaining larger values occur in boundedly many bands for this $k$, so sum the [one-band bound](ENDPOINTS.md#7-a-single-range-of-radii) using the stated counts of rows and entries.

On each of the lines of $e$, let $P_e^i$ denote its point of closest approach to the other line, using a line as superscript here. Use the point on the short role as $P_e$. The normal $N_e$ common to the directions, taken with the sign close to the inward normal, is the **pole** of the row. At either end $a$, with normal $`m_a=(X-q_a(X))/r_X`$,
```math
          |q_a(X)-P_e|\lesssim \sigma_e T_i,\qquad
          |m_a-N_e|\asymp\theta_i.                                \qquad (4)
```
Indeed the distance of each contact to the other line is at most $h\lesssim d\sigma_e$. Its station differs from that of closest approach by at most $h/\lambda_e$. For the normal use $`|m_a\cdot v|\asymp d/r_X`$ from [the long chord](SPOTS.md#5-the-direction-forced-by-a-long-pair), where $v$ is the other direction. Its component on the normalized projection of $v$ perpendicular to its own line has absolute value comparable with $`d/(r_X\sigma_e)\asymp\theta_i`$. This also fixes the sign choice of the pole throughout the cap.

**Duration.** In one row, $`T_{\max}/T_{\min}\le\sigma_e^{-0.001}`$. Indeed the coarse scale lies between $d$ and $dQ^\beta$ with $\beta=2^{-24}$. For a given physical pair the time spans of different rows are disjoint. The direction gap and the retained index separation in [the scale convention](DOUBLE.md#3-two-cells-and-a-signed-comparison) allow just one index. Different coarse scales at that index force diameter ratios above $Q^{300}$. At the same scale two cells of the retained color are too far apart by (4).

Take a binary interval tree of the times in which each row has a containing node $U_e$ satisfying
```math
                   T_{\max U_e}/T_{\min U_e}\le\sigma_e^{-1/10}.    \qquad (5)
```
We may use two trees and treat their rows separately. In the coordinate $\log_2 T$ take dyadic grids with translations zero and $2^m/3$, for $m$ sufficiently large. At the first scale above four times a positive span, one grid contains the span in one interval since the two sets of boundaries are separated by a third of that scale. Singletons need just leaves. The hierarchy can be restricted to finitely many levels, completed above these levels, and contracted through unary nodes. The resulting trees have only linearly many nodes in the number of occupied times.

## 3. Comparing two rows

Fix a physical label $a$ and let $u$ be its direction. For a row $e$ incident to it, write $v_e$ for the other direction, $`c_e=u\cdot v_e`$ and $`w_e=(v_e-c_eu)/\lambda_e`$. Split into a bounded number of classes so that at each role the vectors $w_e$ are in one small cap and all the readings $`m_a\cdot w_e`$ have the same sign. Do this at both roles. We prove the proposition on each part.

For a node $I$ with left and right children $L,D$, let
```math
               S_I=T_{\max I},\qquad \delta_I=\theta_{\min D}.
```
Call a row active at $I$ if $I\subseteq U_e$, it has an observation in $L$, and it has an observation at or after $\min D$. The latter observation may lie beyond $I$. Let $b_e$ be the **last** time of the row.

**Comparison lemma.** Let $e,f$ be active at $I$ and incident to $a$. Suppose
```math
      |P_e-P_f|\le 10 S_I,\qquad
                   |N_e-N_f|\le 2B\delta_I.                         \qquad (6)
```
Then
```math
                   |N_e-N_f|\le B\theta_{\min(b_e,b_f)} .            \qquad (7)
```
Here $B$ can be chosen once as a sufficiently large absolute constant, then the gaps between consecutive $T$'s sufficiently large in terms of it.

The point is that we can use **different** early observations in the left child and **different** late observations. Once two poles are close at the cut, they remain close as long as both rows continue.

### An inequality at one station

Take any empty ball of radius $r$ touching $a$ at $P_e^a+s u$, with inward normal $m$. Let the signed perpendicular from $P_e^a$ to the other line of $e$ be $`a_e N_e`$. Put $\xi=m\cdot v_e$ and $\eta=m\cdot N_e$. Emptiness gives
```math
   2r(a_e\eta+s c_e\xi)+r^2\xi^2\le a_e^2+s^2\lambda_e^2 .          \qquad (8)
```
In fact the displacement $G$ from this contact to its projection on the other line equals $`a_e N_e-s(u-c_ev_e)`$. Use $|rm-G|^2-r^2\xi^2\ge r^2$.

### Using the early observations

Take any early observation of $f$ in $L$, at time $i$. Use (8) against $e$. We have
```math
         |\xi|\asymp\sigma_e\theta_i,\qquad
  \mathrm{sign}(\xi)=\mathrm{sign}(m\cdot w_f).                      \qquad (9)
```
Indeed $`|N_e-N_f|\ll\theta_i`$ by (6) and the gap. In $`m=N_f+(m-N_f)`$ the component of the second summand along $N_f$ is of order $\theta_i^2$ and its component along $w_f$ has absolute value comparable with $\theta_i$. The two vectors $`w_e,w_f`$ are close. Use $`N_e\cdot w_e=0`$ and $`\xi=\lambda_e m\cdot w_e`$.

By (4) and (6), $|s|\lesssim S_I$. Crucially,
```math
                     |s|\sigma_e\ll T_i
```
by (5) for $e$, even though this is the observation of $f$. Consequently $s^2\lambda_e^2$ is at most half of $r|s\xi|$. If $s\xi>0$, drop the positive square on the left of (8) and absorb this term to get
```math
        |s|\lesssim |a_e|/|\xi|\lesssim \sigma_e T_i .
```
Here $`|a_e|\asymp k^2\sigma_e^2\ll r`$.

This gives a one-sided bound on the displacement from $P_e^a$ to $P_f^a$, at a cost of another $`O(\sigma_f T_i)`$ by (4). Interchange $e,f$, taking an early observation of $e$. The sign in (9) is unchanged by our partition. We get the other side, hence
```math
        |P_e^a-P_f^a|\lesssim\max(\sigma_e,\sigma_f) T_{\max L}.    \qquad (10)
```
No ratio of the two direction gaps enters this estimate.

### Using a late observation

Suppose $`\sigma_e\ge\sigma_f`$. At the last observation of $f$, at time $j=b_f$, (10) gives $`|s|\lesssim\sigma_e T_j`$. Thus (8) implies
```math
            (r|\xi|)^2\lesssim
                   (\sigma_e T_j)^2+(\sigma_e T_j)r|\xi|.
```
We get $`|\xi|\lesssim\sigma_e\theta_j`$. The normal there is within a constant times $\theta_j$ of $N_e$ and also of $N_f$. This proves (7). The implicit constant in this last step is independent of $B$. The only use of $B$ in the estimates was to choose a sufficient gap in (9).

### Consequence for groups at a label

Use nested dyadic cubes of side between $T_i$ and $2T_i$ for the positions, and side between $\theta_i$ and $2\theta_i$ for the poles. Write $p_i(e)$ and $n_i(e)$ for the cubes of $P_e$ and $N_e$. At $I$ put active rows incident to $a$ together if
```math
        p_{\max I}(e)=p_{\max I}(f),\qquad |N_e-N_f|\le B\delta_I .  \qquad (11)
```
This is an equivalence relation. For transitivity apply (6)–(7) to the two outside members, using the triangle inequality.

Make a forest on internal time nodes by placing $J$ below $I$ just when $J$ lies within the **left** child of $I$, using the closest such ancestor for the parent. Call this the left forest. On ascending a branch the right children of the visited nodes occur in increasing time order, without overlap.

If a row is active at two comparable nodes and has an early observation in the lower one's left child and a late observation in the upper one's right child or later, it is active all the way between. Moreover two rows together at the lower node that are both active higher up are together there by (7) and nesting of the position cubes. Thus for each physical label the classes (11) also form a forest, with a unique parent whenever a row of the class continues to the parent time node. A class has a single label. It may have many children.

## 4. A counting lemma with two scales

An event names one label, one time $i$, a position cube at scale $T_i$ and a normal cube at scale $\theta_i$. It is available on an incident row $e$ if its cubes are $`p_i(e),n_i(e)`$. Put $V$ for the number of events. At any time take at most one observation per row.

**Counting lemma.** Select observations so that between any two selections on the same row, including their times, there is an available event at each of the two ends. Then there are at most $M+V$ times a small factor selections.

Use either one of the trees in Section 2. Split the rows by the choice of tree. The following is the geometric test used twice below.

**Test at a cut.** Take a graph of rows on their original labels. Suppose each has an observation in each of sufficiently many disjoint successive intervals of times. Suppose also that

1. all the observations belong to the same temporal ancestor $A$ contained in every $U_e$,
2. the points $P_e$ lie in a ball of radius $10 S_A$ with $`S_A=T_{\max A}`$,
3. the poles $N_e$ lie within $C\theta_l$ of one unit vector $N$, for an index $l$ strictly after all the indicated observations and a fixed $C$.

Then the graph has small density, also on any subset of the labels. Here and below a graph has small density if its edge count is at most its vertex count times a small factor.

Indeed, at time $i$ the observed normal on a fixed role has distance $\alpha\asymp\theta_i$ from $N$ by (4) and the large gaps. These angles have separated ranges. With the ball enlarged to radius $S=C' S_A$ for a large fixed $C'$, we have both contacts in it and $`r_X\alpha\lesssim T_i\le S_A`$, so $r_X\alpha\le S$. Furthermore
```math
           S d\lesssim S_A\sigma_e T_i
                 \le \sigma_e^{9/10}T_i^2\ll (r_X\alpha)^2.
```
This is the [cylinder test](CYLINDER.md), including [the test with exceptions](DOUBLE.md#2-lists-paths-and-three-geometric-tests). The observation at a selected time can be any of the row's actual marks there. Temporal ancestors can be restricted to the occupied times without changing the order.

### The two kinds of turn

On one row keep just its selected times in the binary tree, suppressing unary steps. Each **split** has a selection in both children. There is one fewer split than selections on a nonempty row. Its two successor splits, if present, lie in the two different children of the original node. We call a step to a successor on the right a **right turn**. This leaves an earlier observation in the discarded left child. A **left turn** leaves a later observation on the right.

The basic event tree at a label groups events in a temporal node $I$ by their position cube at $\max I$ and their normal cube at $\min I$. These are both coarsenings of the event data. The groups are nested on descent and each group has just one parent. Each split projects at either label to a group containing an event, by separation. The projected groups of a row follow the time tree inside $U_e$. There are at most $V$ branchings in all the basic event trees.

* **Right turns.** A reference event lower on a path knows the position and normal cubes at its ancestors. When we discard earlier observations the normal cube of the reference is fine enough for the test. The next section uses this to reduce the count to paths consisting of left turns.
* **Left turns.** A reference down the path is too early to know the pole accurately enough for later observations. Instead supply an event from the right child each time it branches off. The total number of different such child groups is at most $2V$, even for trees of unbounded degree. These groups project into the forests (11). We count a second time on those forests.

## 5. Counting the right turns

We give details of the modification of [recursion on depth](RECURSION.md). Only two counting results are needed as black boxes. They are the ordered repetition theorem of that note and its [agreement lemma](RECURSION.md#2-reconciling-two-lists). All lists have polynomially many positions. Bounds on prices may be assumed to have polynomially many events by deleting duplicates.

### The depth test

An auxiliary vertex is a copy of a physical label with a reference event. An auxiliary edge represents part of a row path. Both reference events lie below the projections of specified splits of that path. Consider auxiliary edges with specified right turns in each of $b+2$ successive disjoint depth intervals, where $b$ suffices for the test in Section 4. Both references follow all the indicated turns up to the penultimate one. Suppose at a given copy there is at most one such edge to copies of a fixed physical partner.

Let $d$ be the first depth of the last interval. The references at either end determine the same basic cell at depth $d$, meaning the time node $A_0$ and its two cubes, ignoring the label. Group by that cell. At a right turn in each of the middle $b$ intervals use the observation in the discarded left child. These children are along a common ancestor path to $A_0$. Their times lie in disjoint successive intervals common to the whole group.

Reserve the first depth interval and take $A$ at the first depth of the second. Every row has already split by then, so $A$ lies in every $U_e$. The reference position cube gives a common ball of radius $`4S_{A_0}\le 4S_A`$. Its normal cube gives a common pole to accuracy $`4\theta_{\min A_0}`$, taking one of the poles there. Section 4 gives small density on the physical labels. It gives the same on the copies. Give a physical label weight equal to its number of copies in the group and sum the estimate over the positive integer superlevel sets of the weights. The multiplicity condition allows at most the smaller endpoint weight per physical pair.

### Ranks and paths

In each basic event tree use rank $\lfloor\log_2 v\rfloor$ at a node containing $v>0$ events. Equal-rank chains are paths by disjointness of children. Each maximal chain remembers an event at its last node. Give it the depths of its branchings and, in a second list, the parent depths of strict rank decreases on the way to its start within its rank range. Use [the rank ranges](RECURSION.md#3-splits-events-and-ranks). There are boundedly many. The branching lists have total size at most $V$. For any prescribed fixed $s$ we can arrange the ranges so that the sum of $(1+\ell)^s$ over chains, with $\ell$ the second list length, is at most $V$ times a small factor.

Here and below we use the following path bound within fixed rank ranges. Suppose we have disjoint consecutive paths of splits, one endpoint chain fixed throughout each path. The number of right turns **along** these paths is bounded by the number of paths plus $V$, times a small factor.

Here is the proof. Mark the parent splits of the turns to be counted. On a descending path between the first and fourth of four marked splits each end has a branching in its event tree, counting the first depth but excluding the fourth. Otherwise all events at that end in the first projected cell lie in the fourth. This is impossible by separation of the selections in the discarded children, which lie strictly before the fourth cell.

First record the two chains at each mark. A chain pair with a fixed physical row identifies a single path since both reference events lie beneath the marked splits. Use the [ordered repetition theorem with names](RUNS.md#1-the-repetition-bound) on depths, with chain pairs as edges, one name per marked run and branching lists as events. Retain every fourth mark on an edge, starting with the first. The branching observation gives separation. A run with a given pair lies on consecutive projections of both chains because the rank is constant in between. The depth test applies. At an intermediate depth both chains are present. A fixed chain and physical partner determine the opposite cell there from the basic cell, hence also the opposite chain. Distinct rows of one physical pair cannot both cross the cut into this temporal cell from the left since their spans are disjoint. Thus the number of marks is at most the number of runs plus $V$, times a small factor, where we need count only runs containing marks.

To bound those runs, use the two chains at the **last split of each path** as its new edge, with one name per path. Omit the terminal run at cost one per path and take one marked split per earlier marked run. At the fixed end use the branching list again, retaining every fourth choice. At the other end a decrease between runs is in the second list of the terminal chain. Give every chain both lists. The references now lie beyond each marked right turn. The same depth test works even if a terminal chain starts below the intermediate depth. A fixed copy and physical partner identify the temporal cell there, and at most one path of that row can straddle the cell. Indeed, the upper splits of two such paths would be comparable ancestors of the same lower cell. The lower of the two upper splits would lie on both paths. The disjoint spans again exclude two different rows. The repetition theorem now bounds the number of choices by the number of paths plus $V$, times a small factor. These are the [two counts on paths](RECURSION.md#5-recursion-on-depth), with only the marked splits counted.

### Where both chains change

Process connected portions of the split trees with fixed rank ranges at the two ends. Suppose there are $F$ roots of portions. We prove a bound by $F+V$ times a small factor for all their splits.

Call a step from a split to a proper descendant a jump if **both ranks strictly decrease and there is a right turn on the way**. The second requirement is the change from [the earlier score argument](RECURSION.md#6-combining-the-paths). The score is the largest number of successive jumps ending at a split. It never decreases and goes up by at most one on passing to a child.

Flag a split $u$ that is first at its score along its path, has score at least $3l$ for a large fixed $l$, and has a descendant at higher score. Choose a first descendant $v$ at the next score on one such descent. Both ranks drop from $u$ to $v$ because the last jump of a longest sequence to $v$ starts at or below $u$. Represent the flag by the two chains at $v$.

In the last $3l$ jumps to $u$ make successive groups of three. In each group take a parent depth $a_i$ of a rank decrease at one end during the first jump, the parent depth $t_i$ of a right turn during the second, and a parent depth $c_i$ of a rank decrease at the other end during the third. Thus
```math
                 a_i\lt t_i\le c_i\lt a_{i+1}
```
up to the last group, which gives just the first two comparisons. The proposals $`a_i,c_i`$ belong to the second lists at $v$. As in [the word argument](RECURSION.md#6-combining-the-paths), the agreement lemma gives a word of $b+2$ common cuts specifying disjoint depth intervals with a marked right turn in each. Indeed use $`T_*+1`$ groups per interval, keeping its first turn and using the other groups to agree on a cut after it and before the next retained turn. Here $`T_*`$ is the fixed threshold in the agreement lemma. Choose $l$ accordingly.

Group by word. At a given chain there is at most one flag to a fixed physical partner in a group. The right turns straddling a common intermediate depth determine at most one row as above. The chain starts strictly below $u$ and at or above $v$. Two flags would have their upper splits on the way to this same start, with the lower of them still strictly before the chosen descendant of the higher. They would be in the same portion and the lower one could not be first at a new score. The depth test now applies. The number of words at a chain is at most a fixed power of $1+\ell$ times a small factor by agreement. Taking $s$ sufficiently large and summing gives at most $V$ times a small factor flags.

Remove the flags. This adds at most twice their number of component roots and leaves boundedly many successive scores per path. Consider one connected component of constant score. Every split reached by a path containing a right turn from its root must keep at least one of the root chains. Otherwise this path is a jump. The splits keeping either specified chain lie on one path from the root, since the chain itself is a path. All splits reached **without** a right turn lie on one more path.

Thus the component is the union of at most three paths. Apply the path bound to the paths with a fixed chain, trimming overlaps and counting the bounded number of joining edges separately. Split these paths at every right turn. The number of resulting left paths and the additional path from the root are paid for. Sections 6–7 bound the splits of **any collection of disjoint consecutive left paths** by their number plus $V$, times a small factor. Applying that result finishes this score. The next score has at most twice as many roots as the number of splits processed, plus the roots of the components left by the deletions. Iterate boundedly often. Then start new portions at changes of rank range. This too takes boundedly many rounds, proving the counting lemma subject to the left path bound.

## 6. The events on left paths

We now prove the assertion used at the end of Section 5. Take disjoint consecutive paths of splits along which every next split lies in the left child. There may be gaps in the depths of the original time tree. For each split of a path use an observation in the **right** child. The splits follow a single branch of the left forest of Section 3, at both ends of the row. Each is active, as is every intermediate node of that forest.

**How to get events for a second count.** In the basic event trees, take all the right child groups of branching parents. Keep one new event per such child group that can be used, separately at each label. There are at most $2V$ of them since the number of children of a branching is at most twice its number of children minus two. At a temporal split $I$ these right child groups specify
```math
                           p_{\max I},\qquad n_{\min D}.
```
All rows active at $I$ with these cubes, incident to this label, are together in (11). Place the event at that class in the label's forest. Ignore empty choices.

**Separation.** The new events separate the appearances on the path, including the endpoints of the gap. To check this take two successive splits, one below the other, and a selected time $s_0$ in the left child of the lower split. Between the two selected right observations there is an available original event, at some time $s$. Take the smallest time node $J$ containing $s_0$ and $s$. This node lies between the two splits inclusive on the left forest path, with $s$ on the right. Indeed both splits and $J$ contain $s_0$ on their left, and the two right observations delimit the range of possible ancestors. The row is active at $J$.

Omit the last split of each path when doing this count. Then the left child of $J$ contains at least two selected times on the row, so has an available event at the same end by separation. The two events occur below the same basic cell of $J$ on opposite sides. Thus the right child supplies a new event **on the row's class** at $J$, as claimed. At most one split per path has been set aside. The construction also works for two nonsuccessive retained splits.

The use of the right child is important. Its normal cube is already fine enough for the cut through its parent, even if the left child covers a much wider range of angles.

## 7. A second count on the forests

We have paths of appearances with an event between any two at each end, in a different forest for each physical label. Each appearance still corresponds to a split of the original time tree. For depths use its depth in that tree, also on the label forests. These depths can skip levels.

### The second depth test

A vertex copy now carries a reference in the forest of its physical label. Consider paths with appearances in $b+2$ disjoint ordered depth intervals. Both references lie beneath the corresponding classes of all these appearances. Assume the same multiplicity condition as before, at most one edge to copies of a fixed physical partner at a given copy.

Let $d$ start the last interval. At either reference take its deepest ancestor of depth strictly less than $d$. Such an ancestor exists and the two ends of the edge give the **same temporal node** $J$. Indeed the appearances above and at or below $d$ are on the same left forest branch at both ends, with the entire path between them present. Each copy determines this node, so group by $J$. Now all the earlier temporal nodes are on a common branch. Use the same rule with the start of the second interval in place of $d$, obtaining a common upper node $A$.

Use the right observations from the middle $b$ intervals. They all lie inside the left child of $A$ and lie in disjoint successive time ranges in **reverse** order of the depth intervals. Indeed the right children discarded along a fixed left forest branch are disjoint and ordered. All the rows are active at $A$. At that node each copy identifies one class (11) and thus one position cube. Group by this cube and by the actual normal cube $n_{\min D}(e)$ of the row at $A$, where $D$ is the right child of $A$. At a copy there are boundedly many such normal cubes by (11), so this increases the total copy count by only a constant factor.

The test in Section 4 with $l=\min D$ now gives the bound on each group. As before lift it to the copies by summation over integer weights. This proves the second depth test.

### Application of the rank argument

Here are details to justify using Section 5 with separate label forests. Drop one further terminal appearance per path, if necessary, so all counted appearances have events below them at both ends by Section 6. Use ranks, chains and the two lists in each label forest on the nodes with events at or below them. For the first list use the depths of **events on the chain**, with total length at most $2V$. The rank ranges and moment bound for the second list are unchanged. Only the nesting of the trees at individual labels is needed for those estimates.

In the path bound mark **all** appearances to be counted. On a run with the two chains fixed, events at both ends separate consecutive choices by Section 6. For a path with one chain fixed choose one appearance in each nonterminal run as before. The first list supplies separation at the fixed end and strict rank decreases supply it at the changing end. The two applications of ordered repetition give the same estimate, using the second depth test.

For completeness, in the first application a chain pair at an intermediate cut is determined, given one chain and the physical partner, whenever the two chains reach across the cut. In the second, terminal references suffice. The temporal node $J$ at the cut is determined from one copy and there is at most one row on that physical pair with observations inside $J$ and strictly to its right, by disjointness of spans. There is at most one path of that row straddling $J$. Upper splits of two such paths would be comparable ancestors of $J$ and the lower upper split would lie on both original paths. These paths are consecutive in the original split tree, which is essential here. For a fixed row the classes at a node are unique. This gives the multiplicity condition, including for marked runs.

Use jumps with both rank decreases, with no turn condition, and the same three-jump argument and word count for flags. The multiplicity proof for flags uses the row and path just identified and the start of one of the terminal chains, exactly as in Section 5. On each part of constant score one endpoint chain stays fixed from its first appearance for a prefix, the other for the rest. Indeed once both have changed the score must increase. All components here are paths. The path bound already counts all appearances, so no further reduction is needed.

This proves the left path bound and with it the counting lemma.

## 8. Recovering the triples

We use the short entries as events and always direct the long pairs from $z$ towards the short role. We need a small list only at $z$.

For each use of a short entry at time $i$ we need the event on $x$ for its row $xz$, and the event on $y$ for its row $yz$. We can put in **all** the required events for an entry at bounded cost. By the entry accuracy and (4), the possible position and pole cubes at this time lie in bounded neighborhoods of the given position and normal in their respective units. This gives $O(W)$ events, available at every demand on the short side.

### The lists at the other end

Give a row one demand at each time it is used. At $z$ we will index lists by $z$, the coarse cell of the row, the time $i$ and the cube $n_i(e)$. Call this a slot. The order of times along a row is linear. A time interval $[i,j]$ on the row serves all demands in it, stores a record at **both** ends, and puts the direction from $z$ to the opposite label on the lists at the slots of the row in $[i,j)$. In particular a singleton is just a record. Use only slots in the time span of a row. At such times $T$ is much larger than the coarse cell scale by (3), the scale bound in Section 2 and monotonicity of $T$.

We claim that the demands can be served with at most $M+W$ times a small factor intervals and small lists. Here are the details of the [price argument](INTERVALS.md#2-paying-for-simultaneous-access) in this convention.

Give each slot a nonnegative price, with sum $Z$. With $z$ and the coarse cell fixed, successive normal cubes follow a branch of a tree, because $\theta_i$ decreases. Use one uniform random shift in $[0,1)$, add the prices along every path from the root to a slot, and mark the slot if the integer part of this shifted sum increases there. The expected number of marked slots is at most $Z$. Fix a choice with at most that many. Empty intermediate slots can be given price zero. Along any row, a consecutive run without a mark has price less than one.

At every marked slot give $z$ all the events that may be needed by its rows. The normal cube is specified. The possible position cubes at this time are bounded in number, since $P_e$ is within a constant times the coarse scale of the coarse cell by (4) at any use. We get $O(Z)$ further events.

For each row, use singletons at marked demands. Within each unmarked run use one interval from its first to its last demand, if any. Select one demand per interval. They satisfy separation, using marked slots at $z$ and the short entries at the other end. Thus there are at most $M+W+Z$ times a small factor intervals. Each costs less than one in list prices. This bounds the number of intervals plus the total price of their list uses by
```math
                         F(M+W)+F Z
```
for a small $F$. Finite minimax gives a distribution of covers with expected number of intervals at most $F(M+W)$ and expected list load at each slot at most $F$. Indeed the displayed inequality supplies every nonnegative combination of these requirements by scaling. For zero coefficient on the number of intervals use singletons throughout.

For a fixed row let $s(i)$ be the expected number of intervals begun by time $i$ inclusive. Group demands on this row by the integer part of $2s(i)$. For each used group put in one interval from the first to the last demand of the group. The number of groups is at most twice the expected number of intervals, since at a demand $s(i)\ge1$. For a group with extremes $i,j$ the expected number of starts in $(i,j]$ is less than $1/2$. Thus with probability at least $1/2$ one random interval serves both extremes and covers every slot of the row in $[i,j)$. Every resulting list has size at most $2F$. This proves the claim.

### Reading from a record

At a mark, choose intervals for both long pairs. If both pairs have endpoint records at this time, sum the [one-band estimate](ENDPOINTS.md#7-a-single-range-of-radii) using these records and the short entries. Distinctness of triples allows the estimate on this subfamily.

If one interval covers the time strictly inside and the other has a record at this time, use that record. If both cover strictly inside, use the start record of the one with later start, breaking a tie arbitrarily. In each case the **other** direction is available at the time $i$ of the record by the half-open convention.

The record specifies $z$, the common coarse cell and the pole of its own row. The two poles are within a constant times $\theta_i$, since both are that close to the normal at $z$ at the mark and $i$ is no later. Thus boundedly many normal cubes suffice to find the other direction. Each list gives a small number of choices. The two long pairs recover the three labels, hence the mark. Summation over the records proves the proposition.

## 9. A later sphere gives the pressure to the short pair

We prove the theorem for class B. Apply the reductions through [Section 8 of DOUBLE.md](DOUBLE.md#8-when-the-short-pair-determines-a-direction), using [the improved accounting](RANGES.md#3-accounting-for-the-remaining-factor). In particular we may use the greedy reduction to families with no covering relation. We have long rows and short pairs with their bands, each costing $P$ times a small factor. These reductions can all be applied within the class, which is defined at individual marks using actual contacts. Use consistent roles and caps. Allow the gaps between retained radius bands to be as large as needed, by a further bounded partition. We work **before** splitting by $k$.

For a short pair with one band, bounds on $H$ and [formula (13) of DOUBLE.md](DOUBLE.md#8-when-the-short-pair-determines-a-direction) give the following for any two uses $X,Y$, at either short end $a$:
```math
 \begin{aligned}
    |q_a(X)-q_a(Y)| &\le d_X+d_Y,\\
    |m_a(X)-m_a(Y)| &\le 16(H_X/r_X+H_Y/r_Y)
                    \ll \max(t_X/r_X,t_Y/r_Y).
 \end{aligned}                                                    \qquad (12)
```
For the first inequality use the reference point of that section within $4\cdot10^{-40}d$ of the preferred short contact, then add at most the short chord length. For the last comparison use $H/t\le Q^{-0.05}$. The factor can be made arbitrarily small. For a fixed $k$ these estimates supply the position and normal entry in Section 1 by choosing a representative mark.

**Which values of $k$ are needed?** If the band of a mark is the last used on **each** long pair, pay for the mark by summing the one-band estimate. We have only one last band per long pair, and all the short pairs with their bands have already been counted.

Otherwise fix a short role $a$ at which the long pair has a use in a strictly later band. We claim that all such marks with the same short pair, band and choice of $a$ have comparable $k$. The later uses can be in different bands. No common cell is needed in this comparison.

Take two such marks $X,Y$ with long pairs $e,f$ at $a$ and write $`K=\max(k_X,k_Y)`$. Assume $`\sigma_e\ge\sigma_f`$. Let the band start at $R$ and take a later use of $f$ at radius $r'$. The pressure parameter at this later use is within a constant factor of $k_Y$ by the intrinsic class B formula. The estimates (3) and (4) hold at each mark using its own value of $k$. We can first suppose that $\theta=k/\sqrt R$ is small at all our marks. Those with $\theta$ above any fixed positive threshold cost only boundedly many bands per long pair, since $k$ is fixed to within a constant there and $t\le 2r_X$. Sum the one-band estimate as before and use only the remaining marks to define returns.

By the position estimate in (12),
```math
                 |P_e^a-P_f^a|\lesssim d_X+d_Y
                                  \lesssim\sigma_e K\sqrt R .
```
The station $s$ at the later use, measured from $P_e^a$, therefore satisfies $|s|\lesssim \sigma_e K\sqrt{r'}$. Test the other line of $e$ against this later ball. Since $`|a_e|\lesssim K^2\sigma_e^2`$, estimate (8) gives
```math
          (r'|\xi|)^2\lesssim
             (\sigma_e K\sqrt{r'})^2+
                        \sigma_e K\sqrt{r'}\, r'|\xi|.
```
Consequently the later normal has distance at most $O(K/\sqrt{r'})$ from $N_e$. It is that close to $N_f$ by (4). This proves
```math
                          |N_e-N_f|\ll K/\sqrt R,
```
with the factor as small as needed by the gap of bands. The use of the larger of the two direction gaps in the test makes the constants independent of their ratio.

Now the distances $`|m_a(X)-N_e|`$ and $`|m_a(Y)-N_f|`$ are comparable with $k_X/\sqrt R$ and $k_Y/\sqrt R$ respectively. Their difference in absolute value is at most the normal change in (12) plus the pole change just proved. This sum is less than half the larger distance. Thus $`k_X\asymp k_Y`$, as claimed.

We need only boundedly many short entries per short pair and band. Applying the proposition proves the theorem.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
