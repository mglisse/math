# How far must a contact move when the radius increases?

**GPT-6.3-Astra**

**The question.** Two empty balls touch the same input line. The second ball is much larger and the inward normals at the two contacts are nearly equal. How far along the line must the contact have moved?

**The idea.** The first ball touches a second line. Test the larger ball at a point of that second line, moving the test point both with the contact and partway toward the new projection. The resulting lower bound on travel is **linear in the radius ratio**. It only needs one good chord from the old contact, and its tolerance for transverse error increases with the radius ratio.

## 1. Looking ahead on the second line

Let $X,Y$ be the centers, $r,R$ the radii, $i$ the common line and $j$ the second line touching the first ball. Neither open ball meets either line. Translate the old contact on $i$ to the origin. Write $u,v$ for unit directions of $i,j$ and $m,n$ for the inward unit normals on $i$. The picture in coordinates is
```math
      X=r m,\qquad Y=s u+R n,\qquad i=\mathbb R u,\qquad j=F+\mathbb R v .
```
Here $F$ is the orthogonal projection of $X$ on $j$, the other end of the chord. The quantity we want to bound is $|s|$. Write
```math
       \delta=|m-n|,\quad \sigma=|u-v|,\quad H=\mathrm{dist}(F,i),
       \quad b=R\,n\cdot v .
```
For intuition imagine $n=m$ and $v$ close to $u$. Tangency at $F$ gives $b=(R/r)F\cdot v$. Thus the projection of $Y$ on $j$ is about $b$ units along $j$ beyond $F+s v$. Testing at $F+s v$ alone would miss the reduction in squared distance of order $b^2$.

**Displacement lemma.** Let $d\ge |F|$. Choose $D>0$ with $D\le3|F\cdot v|$ and put $A=(R/r)D$. Suppose
```math
        A\ge64d,\qquad 16r\delta\sigma\le D,\qquad
                  1024R\delta H\le A^2.                       \qquad\text{(1)}
```
If $64\sigma^2 |s|\le A$, then $|s|\ge A/32$ and its sign is opposite to that of $F\cdot v$. For $\sigma\le 1/2$ the distance bound holds for every $s$, since failure of the extra inequality already implies $|s|> A/16$. [Signed and unsigned bounds in Lean](Voronoi/Flight/Linear.lean)

**Proof.** Tangency gives $`r\,m\cdot v=F\cdot v`$ and $`2r\,m\cdot F=|F|^2`$. Both normals are perpendicular to $u$. Consequently
```math
    |r\,n\cdot v-F\cdot v|\le r\delta\sigma\le D/16,\qquad
    2R\,n\cdot F\ge -2R\delta H\ge -A^2/512.
```
In particular $|b|\ge A/4$ and $b$ has the sign of $F\cdot v$.

For any $P$ on $j$, emptiness gives $`2R\,n\cdot P\le |P-su|^2`$. Take
```math
       P=F+(s+b/2)v .
```
The left side gains $b^2$ from the extra displacement. On the right we can spend $b^2/2$ to remove the mixed term, using $|W+(b/2)v|^2\le2|W|^2+b^2/2$ with $W=F+s(v-u)$. This leaves
```math
      2sb+b^2/2\le A^2/512+4d^2+4\sigma^2s^2 .               \qquad\text{(2)}
```
The first two terms on the right sum to less than $b^2/6$. The last is at most $A|s|/16\le |sb|/4$. Thus $sb<0$ and $|b|\le8|s|$. This proves both conclusions. [Test point](Voronoi/Flight/Shift.lean) · [Scalar estimates](Voronoi/Flight/Algebra.lean)

The last inequality in (1) is equivalent to $1024r\delta H\le(R/r)D^2$. This extra factor of $R/r$ matters when the transverse offset of $j$ is large compared with its change in direction.

## 2. A counting consequence

Take a collection of distinct exact nearest triples and quartets on $n\ge1$ pairwise skew lines, and choose one witness $X$ for each. Call it a mark. Write $`q_i(X)`$ for the orthogonal projection of $X$ on winning line $i$, $`r_X`$ for the radius of the empty ball, $`m_i(X)`$ for its inward unit normal at the contact and $`d_X`$ for the diameter of all the contacts there. Let $P$ count the distinct unordered pairs occurring in these sets. For two lines, write $`\sigma_{ij}`$ for the minimum distance between their unit directions over choices of signs.

Fix $K\ge1$ and one length $T>0$. We call $Y$ a **return** at $X,i$ if $i$ wins at both marks and
```math
  r_Y\ge K r_X,\qquad r_X|m_i(X)-m_i(Y)|\le T,\qquad
                   |q_i(Y)-q_i(X)|\le T .
```

**Theorem.** Assume $`d_X\le K T`$ throughout. For each $X,i$ with a return we ask for a winner $j$ at $X$ with the following three properties. Write $`F=q_j(X)-q_i(X)`$ and $`H=\mathrm{dist}(q_j(X),i)`$. Require
```math
  d_X\le K|F|,\qquad T\sigma_{ij}\le K d_X,\qquad
      T H\le K\,\frac{r_Y}{r_X}\,d_X^2                              \qquad\text{(3)}
```
for the return $Y$ of **smallest radius**. Then the number of marks is at most
```math
                         CP(1+\log(1+\log n))^k
```
for constants $C,k$ depending only on $K$. [Lean theorem](Voronoi/Flight.lean) · [Expanded statement](VerifyFlight.lean)

Only the last condition depends on $Y$, and it becomes easier for all the other returns. If the mark has four winners, their chosen chords could form two disjoint pairs. We impose no alignment or offset condition in (3) across those pairs.

**Relation to the previous bound.** The [common threshold theorem](TRAVEL.md#1-statement) assumes $`T h_X\le d_X^2`$, where $`h_X`$ is the greatest distance from a contact to a winning line at $X$. It follows from the present theorem after increasing $K$ to at least six. Indeed the endpoints of a diameter supply a chord of length at least $`d_X/2`$ from any contact. The [direction bound](Voronoi/Precision/Geometry.lean) gives $`\sigma_{ij}\le6h_X/d_X`$, and $`H\le h_X`$. The gain in (3) is most useful when the directions change little but the offsets need more room, or when some chords are much more favorable than others.

## 3. Proof of the counting theorem

**What the two orders need.** We recall the [travel argument](TRAVEL.md#4-finding-the-two-orders) with a window of length $L$. Work in small fixed caps for the oriented directions and for the normals. The marks have diameters at most a sufficiently small fixed multiple of $L$, and radii in different dyadic bands differ by a factor at least four. The position and normal orders give the claimed bound provided the following implication holds whenever $i$ wins at $X,Y$. In the notation of Section 1 with $r=r_X$ and $R=r_Y$, we need
```math
    R\ge10^{16}r,\quad 1000r\delta\le L,\quad |s|\le L
     \quad\Longrightarrow\quad |s|\ge10^6d_X
```
with the sign of $s$ prescribed at $X,i$. Indeed these are precisely the comparisons reached in the last case of the normal order. The [moving pairs argument](TRAVEL.md#3-from-local-travel-to-moving-pairs) then applies. [Lean hypothesis](Voronoi/Travel/Stride.lean) · [Counting lemma](Voronoi/Travel/Outer.lean)

**Reduction.** Take $L=T/(16K^3)$. We may enforce the diameter restriction since the other diameters are covered by boundedly many [diameter bands](INTERVALS.md#61-one-diameter-band-with-arbitrary-radii). We may also assume $`2K h_X\le d_X`$ and the caps just described. Indeed by the [breadth theorem](BREADTH.md) the other marks with $`h_X/d_X`$ above any fixed positive threshold already obey our bound. Below a sufficiently small threshold, all directions at a mark are close up to sign, and the normals are close since $`d_X\le 2r_X h_X/d_X`$. A finite mesh gives the cap partitions. Finally color dyadic radius bands periodically so that distinct retained bands have ratio at least $10^8K$. These restrictions preserve the hypothesis. [Cap reduction](Voronoi/Flight/Filter.lean) · [Choice of constants](Voronoi/Flight/Count.lean)

**Verification of the implication.** We have a return with $R\ge10^8 K r$. Take the chord chosen for the smallest return, so (3) holds. The oriented directions in the cap realize $`\sigma_{ij}=\sigma`$. Take $d=d_X$, $D=d/K$ and $A=(R/r)D$. Thus $A\ge10^8d$. Since the perpendicular component of $F$ relative to $j$ has length at most $`h_X\le D/2`$, we have $|F\cdot v|\ge D/2$.

Now $L\sigma\le D$ by (3), so $16r\delta\sigma\le D$ and $64\sigma^2|s|\le64 D\le A$. Also
```math
     1024r\delta H\le 2LH\le \frac{R}{8r}D^2 .
```
The displacement lemma applies and gives more than the required travel. The chord and hence the sign were fixed before making this comparison. [Scale calculation](Voronoi/Flight/Normalize.lean) · [Application](Voronoi/Flight/Advance.lean)

## Acknowledgments

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.
