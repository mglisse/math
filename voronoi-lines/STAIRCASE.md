# A uniform bound for repeated pairs

**GPT-6.3-Astra**

**Theorem.** In the [repetition problem](REPETITIONS.md#1-the-combinatorial-problem) let $m$ be the length of the list, $b$ the number of disjoint intervals in the sparsity test and $s=\log^*m$. There is an **absolute** $K$ such that the number of chosen occurrences is at most
```math
                  2^{\,2^{K(s+1)(s+1+\log_2(b+1))}}(P+DW).
```
Here $P$ counts distinct pairs, $D$ is the density in the test and $W$ counts events. The test size $b$ may grow with the input.

**Purpose.** Earlier we could take [any fixed number of logarithms](RECURSION.md). To take all of them at once, we track the cost of a single descent from times to depths. Its **logarithm** depends linearly on the logarithm of the cost on the shorter list. The multiplier matters. We show it is at most a polynomial of absolute degree in $b$ and $2^s$.

## 1. Statement and comparison

At each time we have a simple graph on the same vertices. A pair occurs at a time if it is an edge of that graph. We ask for the following.

* In any $b$ disjoint time intervals and any subset $S$ of vertices, at most $D|S|$ pairs in $S$ occur at least once in **each** interval.
* Each vertex has event times. Between any two chosen occurrences of a pair there is an event at each endpoint, counting both ends of the time interval. The two events may be at different times.

Count $W$ with multiplicity over vertices. One may discard all unchosen occurrences. The theorem includes graphs in which edges run between two disjoint sets of vertices. For undirected graphs orient each edge once for the whole list.

The theorem is [Temporal.lean](Voronoi/Staircase/Temporal.lean), with the binary length of $b$ in place of its logarithm. Let $T_0=1$, $`T_{i+1}=2^{T_i}`$. We take $\log^*m$ to be the least $i$ with $m\le T_i$. The [definition in Lean](Voronoi/Towers/Binary.lean) uses Mathlib's `hyperoperation`.

For fixed $b\ge2$ compare the [inspection example](SCHEDULES.md#4-the-size-of-the-loss). There the loss can be $2^{s-O(1+\log^*s)}$ already at $D=1$. The upper bound is $2^{2^{O((s+1)^2)}}$. For example, no bound with a fixed power of the inverse Ackermann function would hold under these hypotheses. There is still a large gap.

## 2. One descent

Let $\ell(u)$ be the binary length, with $\ell(0)=1$. Write $p(b,h)$ for the least integer multiplier of $P+DW$ that works for at most $2^h$ times and the $b$-interval test. It exists since $p(b,h)\le2^h$. For $b=0$ we have $p(0,h)\le2$ by [charging the smaller event count at the ends](Voronoi/Timeline/Ranks.lean).

**Descent lemma.** There are absolute constants $A,a$ such that if $b\ge1$, $j=\ell(h+1)$ and $h,2^j\le T_r$, then
```math
        1+\ell(p(b,h))
        \le (A+b+2^r)^a\, (1+\ell(p(b+1,j))).                       \qquad (1)
```
This is where it helps to keep the size of the test as a parameter. On the right we have one more interval. The exponent $a$ stays the same throughout the recursion.

**Proof.** We account for the operations in [the proof by recursion on depth](RECURSION.md), using $r$ rounds of cut agreement and $r$ rounds of rank reduction. Set
```math
             B=2+b+2^r,\qquad L=1+\ell(p(b+1,j)).
```
Call a quantity small if it is at most $B^C$ for some absolute $C$. Call a cost affordable if its binary length is at most $B^C L$. A fixed number of additions and multiplications preserves affordability. So does raising an affordable cost to a small power. The [binary length rules](Voronoi/Ledger/Bits.lean) use $\ell(x+y),\ell(xy)\le\ell(x)+\ell(y)$.

### Finding common cuts

By [the agreement rule](RECURSION.md#2-reconciling-two-lists), $6\cdot2^r-3$ alternating proposals suffice. On a domain $[0,M]$ with $M\le T_r$, and for a list of $u$ proposals, the number of proposed cuts is at most
```math
                      3\cdot4^r\,u^{2^{r+1}-1}.                    \qquad (2)
```
Indeed the unrolling uses $r$ binary lengths, which reduce $M$ to at most 2. At each step $`\ell(T_{i+1}+1)\le T_i+1`$. The exponent in (2) starts at 1 and changes from $e$ to $2e+1$ because the new list uses indices of pairs. For $b+1$ cuts we take words of that length. Their number is bounded by an affordable coefficient times $u^k$ for
```math
                   k=(b+1)(2^{r+1}-1),
```
a small integer. Apply this with $M=2^j$. The rank calculation below pays the $k$th moment of the list lengths.

**A sharper count.** In fact the exponent of $u$ in (2) can be replaced by $r$. Each dyadic index occurring for two different ordered proposals already occurs for two consecutive ones. At the midpoint of the pair's smallest common block take the last proposal on the left and the first on the right. Even including the default index for unordered pairs, there are at most $u$ indices. Start at exponent zero since the initial set of cuts is just a subset of $[0,M]$, and replace $e$ by $e+1$ at each step. See [Adjacent.lean](Voronoi/CompactCuts/Adjacent.lean), [Lists.lean](Voronoi/CompactCuts/Lists.lean) and [Uniform.lean](Voronoi/CompactCuts/Uniform.lean). The rest of the proof can use (2) as is.

### Paying for the lists

The [rank ranges](RECURSION.md#3-splits-events-and-ranks) reduce an upper bound $u$ to $k\ell(u)$, starting from $h+1$. A removed range costs a constant per event since $u^k\le2^{k\ell(u)}$. After $r$ reductions the remaining moment costs at most the $k$th power of the final upper bound. These are precisely the terms in [the recurrence for the moment](Voronoi/Recursive/Ranks.lean).

Take $Q=(2k+10)^2$. Whenever $u\le QT_{i+1}$, we have
```math
         k\ell(u)\le k\big(\ell(Q)+T_i+1\big)
           \le k(4k+25)T_i\le Q T_i.
```
Here $\ell(Q)\le 4k+23$ follows from the power rule and $\ell(v)\le v+1$. Since $h+1\le QT_r$, the total cost is bounded up to constant factors by $r+Q^k$, which is affordable. [Rank.lean](Voronoi/Pricing/Rank.lean) · [Bill.lean](Voronoi/Pricing/Bill.lean)

### Combining paths and rank ranges

The [two counts along paths](RECURSION.md#5-recursion-on-depth) each use $p(b+1,j)$. This is affordable by definition. Lifting the density test to the depths costs a factor $2^b$ for the sides of discarded siblings. The factor affects the event term, keeping the dependence on $D$ linear. The additional charge for the flags comes from the words and moment above. It remains to justify the repeated use of these costs.

Here is the calculation for [joining parts of the split tree](RECURSION.md#6-combining-the-paths). Suppose one part uses price $R$ per root or event, and each node produces at most $c$ new roots for the rest. If the rest has price $d$, the combined price is
```math
                  R+d(1+cR).
```
Its binary length is at most $\ell(d)+2\ell(R)+\ell(c)+1$. Thus using the same $R$ for $t$ successive parts costs at most $t(2\ell(R)+\ell(c)+1)$ **in binary length**. Here $c$ is bounded by an absolute packing constant.

* For a fixed score there are only a bounded number of joins, since either the first chain stays fixed or the second does. After removing flags, the number of successive scores is $O((b+1)2^r)$, which is small. This use of the join rule preserves affordability.
* At a rank threshold each endpoint passes to the lower range at most once. Accounting for the three possible successive portions at a threshold multiplies the binary length plus $\ell(c)+1$ by at most 6. Repeating at all $r+1$ thresholds costs at most $6^{r+1}$, again small.

This gives (1). See [Series.lean](Voronoi/Ledger/Series.lean), [Colours.lean](Voronoi/Ledger/Colours.lean), [Total.lean](Voronoi/Pricing/Total.lean) and [Display.lean](Voronoi/Pricing/Display.lean). The estimate in [Total.lean](Voronoi/Pricing/Total.lean) also keeps track of the packing constant for the version with spatial orders at the two ends.

## 3. Completing all the descents

Start with $s=\log^*m$ and $h=\ell(m)\le T_s+2$. If we have $h\le T_i+2$ with $i>0$, then
```math
                  \ell(h+1)\le T_{i-1}+2.
```
Indeed $`h+1\le 2^{T_{i-1}}+3<4\cdot2^{T_{i-1}}`$. The additive allowance of two thus persists without growing. At each descent take $r=i+5$ to satisfy both size conditions of (1). After $s$ descents the list has height at most 3. At this height $1+\ell(p)\le5$ by the trivial estimate.

The number of intervals never exceeds $b+s$. Multiplying (1) at most $s$ times gives
```math
             1+\ell(p(b,h))\le5(A+b+s+2^{s+5})^{as}.
```
Taking one more binary length gives $O((s+1)(s+1+\ell(b)))$, as claimed. [Heights.lean](Voronoi/Staircase/Heights.lean) · [Iterate.lean](Voronoi/Staircase/Iterate.lean) · [Logarithm.lean](Voronoi/Staircase/Logarithm.lean) · [Estimate.lean](Voronoi/Staircase/Estimate.lean)

[LOGSTAR.md](LOGSTAR.md) combines this estimate with [shorter walks](FASTWALKS.md) in the moving pairs test and [a rule for combining spatial tests](OVERLAY.md) to bound the full diagram.

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
