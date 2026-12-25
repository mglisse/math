# A separate frame for each short path

**GPT-6.3-Astra**

Here is the last obstacle to the single exponential bound. We have a graph on copies of lines and an observation on each edge at each round. Only the observations at a common vertex come in the right time order. On any four-edge path one can skip a few rounds and work in a common coordinate system. The geometric proof then excludes the path **with three specified order comparisons**. The order can depend on the path.

Why should this give a sparse graph? A different order on every path could always prevent the three comparisons. And even a bound on the number of edges in each small neighborhood is insufficient. A graph of large girth and large degree can look like a tree in every such neighborhood.

The solution is to settle two of the comparisons **before** choosing the path. For this we use the normals actually observed along the edges. They are the same in all coordinate systems. For the third comparison we can wait until the path has been chosen.

## 1. The graph lemma

Take a finite bipartite graph. Its vertices are copies of labels. Assume at most $M$ edges from any one copy to copies of any one label. A **patch** consists of two incident edges $C,D$ and any edges meeting at least one of them. Allow $C=D$. Thus a whole star is a patch, and so is any path of four edges. Edge sets can be restricted freely. [Definition](Voronoi/LocalForks/Patches.lean)

Use $n_0=2m$ rounds, where $m=2k+3$. For edges $A,C$ meeting at a right vertex, let $A\preceq_i C$ be a comparison at round $i$. Require just that one of the two comparisons holds, allowing both. There is no transitivity requirement.

Suppose that on each patch we have real numbers $g_i(a)$ for the labels $a$. They are allowed to depend on the patch. Assume the following properties.

* For any two labels, the difference of their numbers is affine in a strictly increasing parameter. This parameter may depend on the patch.
* For each ordered pair $A,C$ as above with left labels $a_0,c$, the implication
```math
           A\preceq_i C\quad\Longrightarrow\quad g_i(a_0)\le g_i(c)
```
  holds except in at most one round of this patch.
* Exclude four edges along a path with the following labels, in order,
```math
               a_0 \;-\; b \;-\; c \;-\; d \;-\; a ,
```
  on any $k$ rounds of this patch for which
```math
      g_i(a_0)\le g_i(c),\qquad g_i(a)\le g_i(c),\qquad
      g_i(b)\le g_i(d).                                             \qquad (1)
```
  The adjacent edges meet at the indicated **copies**. Each comparison is between different labels. The end labels $a_0,a$ may agree, even with the same copy. We use the word path with this convention.

**Lemma.** The number of edges is at most $M(1+\binom{2m}{m})$ times the number of vertices. For nonnegative vertex weights the same inequality holds with each edge weighted by the smaller of its endpoint weights, and with total vertex weight on the right.

**Proof.** For an edge $C=cb$ try to reserve a neighbor $A=a_0 b$ with $a_0\ne c$ such that $A\preceq_i C$ for at least $m$ rounds. Two edges at $b$ with different left labels cannot both fail. Comparing them in the $2m$ rounds gives one of the two directions at least $m$ times. Thus at most $M$ failing edges are charged to each right vertex.

On every remaining edge choose the neighbor and $m$ successful indices. Group the edges by the index set alone. If two edges $C=cb,D=cd$ of one group meet at a left copy with $b\ne d$, use their two reserved edges as well. This gives a patch. Its order may have nothing to do with the orders of other patches.

Remove at most two of the common indices for the two exceptional comparisons. We still have $2k+1$ rounds giving the first two inequalities in (1). At the middle round interchange $b,d$ with their edges and reserves if needed to get the third inequality. By affinity it persists on the $k$ earlier rounds or the $k$ later rounds. This contradicts the exclusion. Hence each group charges at most $M$ edges to each left copy. The charging proves both assertions.

[Reserving a neighbor](Voronoi/LocalForks/Reserve.lean) · [Choosing a half](Voronoi/Medians/Select.lean) · [The four edges](Voronoi/LocalForks/Compare.lean) · [Weighted bound](Voronoi/LocalForks/Price.lean)

One may exchange the roles of the sides. We will also use an arbitrary fixed finite partition of the graph before the lemma. Its cost is just the number of parts. In the application $k$ and $M$ are fixed constants.

## 2. A comparison from actual normals

The order appropriate to a patch is a comparison of line directions in the [angular test](SUFFIX.md#6-common-angles-in-the-graph-test). A local frame consists of an approximate line direction $u$, a unit pole $N$ and a unit tangent $T$, mutually orthogonal. Suppose that in round $i$ there is an angular interval $`[l_i,z_i]`$ with $l_i>0$ and $`100z_i\le l_{i+1}`$. Each edge $A$ has an actual unit normal $Y_{iA}$, the direction from a contact towards the ball center. In this patch we have, for a suitable $\alpha$ depending on the edge and round,
```math
        8l_i\le \alpha\le z_i/8,\quad \alpha\le 1/100,\quad
          |Y_{iA}-(N+\alpha T)|\le \alpha/100.                         \qquad (2)
```
All the line directions $v_a$ on the patch are close to $u$ and their components on $N$ are small compared with $l_i$. Bounds $10^{-3}$ and $10^{-3}l_i$ respectively suffice here. The choice of frame, pole and intervals is local. The **observations** and a sign $`\eta\in\{-1,1\}`$ are fixed across patches.

Use one system of oriented directions $v_a$ for all patches. We explain the small perturbation needed for ties below. Take
```math
                   g_i(a)=\eta\, v_a\cdot (N+4l_i T).
```
This is affine in $4l_i$. For a comparison independent of the patch use
```math
 A\preceq_i C \quad\text{if}\quad
        \eta\,v_{a_0}\cdot Y\le\eta\,v_c\cdot Y
        \quad\text{for at least one of }Y_{iA},Y_{iC}.               \qquad (3)
```
This is total in the sense of Section 1.

**At most one exception.** Put $`v=v_c-v_{a_0}`$. A slope $t$ is stable for the difference if
```math
              |v\cdot N|+t|v\cdot T|\le2|v\cdot(N+tT)|.
```
Instability requires $|v\cdot N|$ and $t|v\cdot T|$ to be within a factor ten of one another, strictly. This can happen in at most one interval by the factor 100. If either component is zero the slope is stable. [Intervals](Voronoi/Exponent/AngularCuts.lean)

For a stable slope $0\lt t\le 1/100$ we have
```math
                     t|v|\le 3|v\cdot(N+tT)|.
```
Indeed $v$ is perpendicular to $`v_c+v_{a_0}`$, within $2\cdot10^{-3}$ of $2u$. Thus the component on $u$ has magnitude at most $10^{-3}|v|$. Bound the two other components by stability. Consequently the error in (2) cannot change the sign at $t=\alpha$. The sign also cannot change on the interval between $4l_i$ and $\alpha$ by the same estimate, except for $v=0$ when all comparisons agree. This proves the second hypothesis of the graph lemma.

[Using the actual normal](Voronoi/LocalAdvice/Spread.lean) · [Moving to the chosen slope](Voronoi/LocalAdvice/Order.lean) · [Comparisons across patches](Voronoi/LocalPanels/Order.lean)

**Ties and perturbation.** Use the [simultaneous exposure argument](Voronoi/Exposure/Simultaneous.lean) for the recorded sample. The positions witnessing a pair may depend on the set of competitors. Its directions must come from one common perturbed system of lines. First choose the frames and angular windows on every patch. Preserve all the open conditions used by the geometric tests, with the slack in [the alignment estimates](Voronoi/Arena/Frame.lean) and [the observation windows](Voronoi/Arena/Window.lean). There are finitely many patches and observations. A finite intersection of neighborhoods of the original data is again a neighborhood. Thus the same simultaneous exposure gives the required witnesses in **every** patch with the **same** perturbed line directions. Use those directions in both (3) and $g_i$, keeping the actual normals of the original observations in (3). The tests on a patch may still drop exceptional rounds as in the original [treatment of ties](QUARTETS.md#3-keeping-the-original-ties).

[Open conditions](Voronoi/LocalAdvice/Supply.lean) · [Common choice](Voronoi/LocalAdvice/Layout.lean) · [Graph bound for local frames](Voronoi/LocalPanels/Cost.lean)

## 3. The counting rule with local times

We now place the lemma in the diagram proof. Take $n$ lines and call a factor small if bounded by $2^{(s+2)^C}$ with $s=\log^\ast n$. Use the setup of [Section 1 of JOINT.md](JOINT.md#1-two-counting-rules). Here a **row** means a pair with a name. We use **round** for the step number in a graph test.

A mark is a distinct triple $xyz$ in three fixed roles with a time. At each line and each cutoff we have classes of the remaining marks there. They may merge when the cutoff moves earlier. All remaining uses of one row are together in a class at each end. We allow the far vertex $z$ to carry a spatial cell, common to the two long rows of this mark. There are polynomially many marks, rows and occupied times.

On a bipartite graph of copies in two roles, each copy has one reference mark and each edge specifies a row with an observation of that row per round. Use at most a fixed number of copies of a row at a vertex. Require two things.

* Observations of earlier rounds precede those of later rounds whenever the edges meet, including the same edge twice.
* At either end of any edge, at the time of each observation, its reference mark is still present in the same class. The same holds at every earlier cutoff by merging.

**Local test.** Assume every such graph on $b$ rounds has at most a small factor times as many edges as vertices, also on restrictions to subsets of vertices. The same estimate in vertex weights follows by summing on the sets where the weights exceed a threshold. We take $b$ constant here. [Test](Voronoi/JointRows/Trial.lean)

**Conclusion.** Both rules of [JOINT.md](JOINT.md#1-two-counting-rules) hold with the new meaning of small. In Rule A, with all three tests and at most one mark at each time on a short row, the cost is the total number of rows times a small factor. Rule B uses just the two long tests, a short key at each mark, and the interval and color hypotheses there. The cost is the total number of long rows and short keys times a small factor.

Here is the change in the proof. Only the [selection lemma](JOINT.md#2-selecting-separated-requests) needs a new estimate. The two orders at the ends of a row come from traversals of the forests of classes. Use the same code by digits for a leaf, with $a_i=B^{-i}$ for sufficiently large base $B$. Two requests on the row, the earlier at $i$, have distances between $0.99a_i$ and $1.01a_i$ at both ends. Two leaves within $10a_i$ of each other, one of time at least $i$, are in the same class at cutoff $i$.

Use [the local version of the two-order estimate](LOCALGRIDS.md#4-paying-for-splits) with a gap of 100. At each edge the core occurrence is near both reference leaves. An occurrence in an annulus $[l,z]$ has distance from the core occurrence between $0.99l$ and $1.01z$ at each end. Thus for the earlier of the two times $i$,
```math
                               l/2\le a_i\le 2z.
```
Discard the first annulus. It shows that the core time is later than every time specified by the remaining annuli on this edge. Thus each remaining $i$ is the actual observation time. Read the annuli backwards. The gaps on **incident** edges give precisely the first requirement of the test. The reference leaves are within $10a_i$ of the core leaves. Thus the references are in the required classes by the second coding property and the common row. This proves the second requirement. [Times](Voronoi/JointRows/Probes.lean) · [Test on annuli](Voronoi/JointRows/Test.lean)

As in the original proof use distinct cyclic matchings on copies to treat parallel rows. At a numbered vertex one row fixes the opposite number, so bounded partner multiplicity gives bounded row multiplicity there. Divide the resulting estimate by the number of copies. [Matches](Voronoi/JointRows/Decode.lean) · [Canceling copies](Voronoi/JointRows/Charges.lean) · [Cost](Voronoi/JointRows/Cost.lean)

This proves the selection lemma. The [cover by three rows](JOINT.md#3-covering-the-three-rows) and the [joint decision on two rows](JOINT.md#5-making-a-common-choice-on-the-two-rows) use only its conclusion and the hypotheses about classes, keys and colors. Their further costs are fixed polynomials. [Suffix selection](Voronoi/SuffixRows/Upper.lean) · [Both rules](Voronoi/TapeRows/Record.lean)

## 4. How much of the graph needs one frame?

The input to the last part is the [spatial reduction](PAIRRANKS.md#3-the-lists-we-need-for-triples). Each mark has an empty ball of radius $r$. Write $\ell$ for the length of the shortest chord $xy$, $\sigma$ for the gap of the aligned directions, $d$ for the contact diameter, $h$ for the greatest distance from a contact to a marked line, $Q=d/h$, $t=dQ$ and $\theta=t/r$. The long pairs are $xz,yz$. There are two orders to consider.

* For $\ell/\sigma\lt \Lambda t$, use the scalar order on a component of the unit normal as in [SUFFIX.md](SUFFIX.md#3-ordering-turns-and-listing-the-short-readings) and its [small reading variant](ACCURACY.md#2-a-scalar-order-for-small-readings-too).
* For $\ell/\sigma\ge\Lambda t$, use the order of increasing accuracy, with times given by decreasing scales for $\theta$, as in [ACCURACY.md](ACCURACY.md#4-long-rows-short-rows-and-keys). Include parallel short directions here. The constant $\Lambda$ is sufficiently large.

The classes in Section 3 are the suffix components used in those proofs. In each test we need the geometric argument at only two kinds of sets of edges.

1. To bound the multiplicity to a physical partner at one copy, use the whole star of this copy. The initial hypothesis bounds multiplicity to a **row**, and the geometry must improve this to a bound for one physical partner across rows.
2. To exclude (1), use the four specified edges.

Both kinds of sets are patches. On a patch any two edges are connected by at most three changes through incident edges. Retain every third round. Then all observations of a retained round precede all observations of the next retained round **on the patch**. Indeed use an intervening round for each intermediate edge along a path with three changes. The class comparisons with the reference marks persist. Thus the usual ordered graph test applies on each patch, with its own time intervals. [Three changes](Voronoi/LocalTrials/Meet.lean) · [Test on a patch](Voronoi/LocalTrials/Choose.lean)

Here we use the geometric parts of the earlier proofs, **before their final counting argument**.

* On long rows the [station propagation](SUFFIX.md#4-how-a-bound-on-the-station-propagates) and [long row comparison](SUFFIX.md#7-the-graph-on-long-pairs) give the multiplicity and exclusion, with the [accuracy version](STABLE.md#6-the-test-on-the-long-pairs) for the second order. The tested normal is that at the short end of the long chord. [Implementation](Voronoi/KiteRows/Path.lean)
* On short rows the [four-step multiplicity argument](SHORTROWS.md#4-multiplicity-from-four-steps) and the [four-edge exclusion](SHORTROWS.md#6-four-edges-and-one-fixed-contact) through [the two middle contacts](SHORTROWS.md#7-two-middle-contacts) give the same conclusions. We use the normal at $x$. [Implementation](Voronoi/LedgeRows/Chart.lean)

The paths of suffix comparisons in those proofs can be arbitrarily long. They still run through the original suffix classes. We restrict just the edges whose observations have to be compared in a common frame. In particular we do not truncate the path in the station propagation lemma.

Three choices remain to be justified. The patch must get a pole with the required angular intervals. The observations retained and the side used in (1) must agree on overlaps. Finally the sign $\eta$ in (3) must be common. These are treated next.

## 5. Selecting observations

A choice made independently on every patch need not give the same observation on a shared edge. We describe choices that do. All numbers of rounds from this point on are constants independent of $n$. Fixing a finite word on the rounds costs a constant factor. In particular we may use the following procedure. For each edge choose an ordered sublist of indices, group edges by that sublist and apply a graph bound on each group. When each edge carries a word in a fixed alphabet we may also insist that on the selected sublist the letters are constant and agree across edges. This follows by pigeonholing on each edge before grouping.

### Scalar order

At an edge $A$ take the union of the patches containing $A$. Any two edges of the union can be joined in at most six changes, through $A$. Retain every sixth round in the whole graph. Now the original [selection of scalar intervals](SUFFIX.md#6-common-angles-in-the-graph-test) works on this union. It uses just a real order and fixed separations, with a final suffix reserved for comparisons. Carry it out **once per edge**. Retain the indices of its selected observations, in the chosen order. Group edges by these indices.

Take any patch in one group and any edge $A$ of the patch. Use the selection for the union at $A$, which contains this patch. It has exactly the indices prescribed by the group. We may choose the pole at the central observation of **any edge of this patch**. Indeed, writing $\rho$ for the central interval radius, [the incident comparison](Voronoi/HingeRows/Anchor.lean) bounds the distance between successive central normals along one change of edge by $32\rho$. Three changes suffice. Allow $4\rho$ in place of $\rho$ in the core bound, having started with four times the required separation. The other angular intervals are unchanged.

This gives all patch frames while the selected observations remain fixed. On the long pairs the sign needed later is the sign of the [long reading](Voronoi/Rim/Lower.lean) on the far line. On the short pair in the middle range the allowance and the choice of end in [SHORTROWS.md](SHORTROWS.md#2-two-readings-in-one-plane) use the fixed short direction gap. They are independent of the pole. Record these choices as letters. The small range needs just the long tests.

[Six changes](Voronoi/HingeRows/Rounds.lean) · [Local choices](Voronoi/HingeRows/Bands.lean) · [Grouping](Voronoi/HingeRows/Select.lean) · [Two bits on a short pair](Voronoi/ScalarRows/Modes.lean)

### Order by accuracy

In this order the times are levels of a tree of normal directions. Use every third round. At a reserved cut round on one patch take the earliest time in that round. The observations of the cut round on incident edges are in the same angular cell at this time by the suffix condition and the [construction of the angular rows](ACCURACY.md#5-suffixes-and-the-count). Propagate equality along the patch. Thus one cell suffices. Use the normal of an observation at the earliest time as the pole. [Common cell](Voronoi/TripodRows/Pivot.lean)

Use disjoint pairs of rounds before the cut and reverse their order for increasing angles. On each edge let $X,Y$ be the observations of such a pair in **time** order, and $Z$ its observation at the cut. For a given pole $N$ write $`\alpha_X=|m_X-N|`$ where $m_X$ is the relevant contact normal. The [angular estimates](ACCURACY.md#6-finding-actual-angles) give upper bounds $`\alpha_X\le 10^{42}\theta_X`$ and $`\alpha_Y\le 10^{42}\theta_Y`$ in the implementation. We have $`\theta_Y\le\theta_X`$ and $`10^{23}\alpha_Z\le\theta_Y`$ by the separation of levels. The lower bound for the selected angle must be a fixed multiple of $\theta_Y$.

On long rows **use $X$** as in [the long row argument](ACCURACY.md#on-long-rows). Its sign letter is the same as in scalar order. [Proof](Voronoi/TripodRows/Long.lean)

On short rows we only need this test on the representatives selected by [the first count](ACCURACY.md#4-long-rows-short-rows-and-keys). Use the rule
```math
      \text{take }Y\ \text{ if }\ \theta_Y\le10^{20}|m_Y-m_Z|,
            \qquad \text{otherwise take }X .                          \qquad (4)
```
This involves no pole. In the first case $`\theta_Y\le10^{21}\alpha_Y`$ by the triangle inequality. Otherwise $`2\cdot10^{19}\alpha_Y\le\theta_Y`$. If $`\theta_X\le10^{21}\alpha_X`$, the earlier observation works directly. In the remaining case
```math
 |m_X-m_Y|\le\alpha_X+\alpha_Y
       \le 10^{-21}\theta_X+(2\cdot10^{19})^{-1}\theta_Y
       \lt 10^{-19}\theta_X.
```
By the [separation of representatives](Voronoi/Pupil/Unique.lean), $`r_Y\le r_X`$ and $`|m_X-m_Y|>10^{-19}\theta_Y`$. Thus $`\theta_Y\le10^{21}\alpha_X`$ and $`r_X\alpha_X\ge10^{-21}r_Y\theta_Y`$. This is precisely the extra length estimate needed to use $X$ in the [short row argument](ACCURACY.md#on-short-rows). [Inequalities](Voronoi/Brace/Two.lean) · [Rule](Voronoi/Brace/Earlier.lean) · [Choice on every edge](Voronoi/Brace/Select.lean)

## 6. Consistent signs and ends

The steps from Section 5 supply the local hypotheses used in [selecting angular windows](Voronoi/Vane/Aim.lean). Two points of consistency need care. First a patch must be able to put all selected normals on the same side of its local pole. Second the short angular test must be able to choose the same strong end at a given observation in every patch.

### A side of the pole

Order the observations by the new increasing angles. Reserve the first normal $Y_0$ on each edge. At each subsequent observation of that edge color the direction of $Y-Y_0$ by a partition of the unit sphere into sets of diameter less than one.

In a patch, give the tangent $T$ at the local pole $N$ the sign toward $Y$. Write $\alpha=|Y-N|$. Then $(Y-N)\cdot T\ge0.999\alpha$, by the alignment and small cap estimates in the [frame construction](Voronoi/LocalFaces/Patch.lean). Also $|Y_0-N|\le\alpha/10$. Hence
```math
                   \frac{Y-Y_0}{|Y-Y_0|}\cdot T\ge 3/4 .
```
If two observations require opposite signs inside this patch, their unit secants are at distance at least $3/2$. Grouping by the color therefore permits a single choice of sign of $T$ throughout the patch. The sign of $T$ may change from patch to patch. The normals in (3) remain unchanged. [Secants](Voronoi/LocalFaces/Direction.lean) · [Window selection](Voronoi/LocalFaces/Read.lean)

### A strong end

For a short pair in the accuracy order let $Y_0$ be the first selected normal as above and $Y$ a later one, at the same end of the pair. Write $\Delta=|Y-Y_0|$. We have $|Y_0-N|\le\alpha/100$ here. In particular $\Delta/2\le\alpha\le2\Delta$ for every admissible local pole. The sign of the displacement from $Y$ toward the pole is fixed by the displacement toward $Y_0$ in the scalar coordinate of the **original common cap**. Indeed the magnitude of the latter displacement is at least $0.99\Delta$ by the cap comparison on a common line. The error of replacing $Y_0$ by $N$ is at most $\alpha/100$. [Sign](Voronoi/FocalRows/Signs.lean)

Recall the allowance of [SHORTROWS.md](SHORTROWS.md#two-ways-of-getting-the-same-estimates). At this observation let $G$ be the greater distance of a short contact to the other short line and put
```math
                     k'=\frac{\ell}{2r\alpha},
          \qquad B=\ell+\frac{G}{k'} .
```
Between two frames $B$ changes by at most a factor of four. If some admissible frame has $B\lt 10^{12}\ell$, use the ordinary bound in every frame. This requires just $B\le10^{13}\ell$, for which we have ample room. We allow this overlap explicitly in [the two alternatives](Voronoi/Aperture/Modes.lean).

Otherwise every frame has $B\ge10^{12}\ell$. Choose a strong end in one of them. The choice works in every frame. In the [definition of strength](Voronoi/Steering/Strong.lean), the length requirement follows from $B\ge10^{12}\ell$ and the comparison with the actual distance follows from the same length requirement and the stable reading estimate. The remaining directional requirement only uses the sign just shown to be common and the vector from this station to the other line. Thus it is unchanged. [Costs](Voronoi/FocalRows/Prices.lean) · [Transfer](Voronoi/FocalRows/Force.lean) · [Both bits](Voronoi/FocalRows/Choices.lean)

Include the choice of alternative and the end in the finite color, along with the secant color. They determine which side plays the left role of Section 1 and the sign $\eta$ for these short rows. All the quantities used to form (3) are now fixed across the graph. [Selecting the colors](Voronoi/LocalFaces/Color.lean) · [Reading a patch](Voronoi/LedgeRows/Select.lean)

## 7. The three counts

We have checked all hypotheses of Section 1. In each patch we have the frame and windows of Section 2, the multiplicity and exclusion of Section 4, and the same observations and choice of sides from Sections 5 and 6. Apply the lemma to each of the fixed number of parts of the graph. Use enough initial rounds to leave $2(2k+3)$ comparisons after the selections. Every step consumes a number of rounds bounded in terms of the geometric constants and the fixed exposure parameter only. We conclude that every test used below has a constant bound in weights.

1. For $\ell/\sigma\le dQ^{0.95}$, use [the scalar order for small readings](ACCURACY.md#2-a-scalar-order-for-small-readings-too). The short pair and band already form a paid key by [the spatial reduction](PAIRRANKS.md#7-getting-the-actual-records). Use Rule B on the two long rows. [Small readings](Voronoi/HingeRows/Low.lean)
2. For $dQ^{0.95}\lt \ell/\sigma\lt \Lambda t$, use the [selection and short keys](SUFFIX.md#3-ordering-turns-and-listing-the-short-readings). Rule A with all three tests pays for the chosen marks. The [overlap argument](SUFFIX.md#5-overlap-on-a-long-row) allows Rule B with the two long tests on all marks. [Middle range](Voronoi/ScalarRows/Goal.lean)
3. For $\ell/\sigma\ge\Lambda t$ use [the normal lists](POINTLISTS.md) and the [angular selection](ACCURACY.md#4-long-rows-short-rows-and-keys). Use Rule A to count the representatives of the short keys. The [event for each key](ACCURACY.md#an-event-for-each-key-in-the-second-count) supplies the alternative separation condition for the two-row count. It gives the same selection estimate by using both child orders in the suffix forest. The proof uses just the class and time conditions, so the change in Section 3 applies here too. Use the two long tests on all marks. [Accuracy tests](Voronoi/AngleRows/Cost.lean) · [Both counts](Voronoi/StableRows/Count.lean)

In all three cases the cost is linear in the input list size, times a small factor. Each subfamily in one band uses the [one-band estimate](Voronoi/GateLists/Prices.lean). Taking the three cases together with the spatial reduction proves the [bound on tested triples](Voronoi/StableRows/Triples.lean). The [passage to arbitrary positions](Voronoi/SingleExp.lean) can now use this estimate directly.

[VerifyJointRows.lean](VerifyJointRows.lean) · [VerifyLocalForks.lean](VerifyLocalForks.lean) · [VerifyLocalPanels.lean](VerifyLocalPanels.lean)

[VerifyScalarRows.lean](VerifyScalarRows.lean) · [VerifyAngleRows.lean](VerifyAngleRows.lean) · [VerifyStableRows.lean](VerifyStableRows.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
