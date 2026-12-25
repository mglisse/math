import Voronoi.LocalJumps.Thresholds

/-!
# Combining paths and transitions at all ranks
-/

namespace Voronoi.LocalJumps

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork LocalGrid
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

open Recursive (cuts Settled bill watches watches_valid watches_cost ceiling packets)

open Recursive (reduced moments listed intervals)

def combined (D b k r h j l W : ℕ) :=
  let B := (D*2)^2
  let R := treeCost D b k r h j
  Plot.series B (Plot.joinCost B W (Plot.series B (Plot.joinCost B R R) (l+1))) (2*(r+1))

theorem assuming_flags (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h) (big : 0 < k)
    (flags : ∀ F : Plot (Fork g A), Settled F P (cuts k r (h+1)) →
      (F.flags (grade P) m).card ≤ R*(C*weight P))
    (F : Plot (Fork g A)) :
    F.Cost (combined D b k r h j₀ m R) (C*weight P) := by
  refine settle (F:=F) (P:=P) (k:=k) (r:=r) (q₀:=h+1) (g.branching one pack A) ?_
  intro G _ s
  refine Plot.combine (R:=treeCost D b k r h j₀) (g.branching one pack A)
    (ordered P) (flags G s) ?_
  intro H l a f
  exact tree_count (r:=r) one pack cmp q p test size card big (s.sub l) f

end
end Voronoi.LocalJumps
