import Voronoi.LocalGrid.Pairs

/-!
# The cost of all changes when one chain is fixed
-/

namespace Voronoi.LocalGrid

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork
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

def charge (D b k r h j : ℕ) := unitCost D b j (2+2*bill k r (h+1))

theorem images (J : Route F) (one : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h) (big : 0 < k)
    (s : Settled F P (cuts k r (h+1))) (f : F.Uniform (grade P a)) (paths : F.Paths) :
    (F.nodes.image (pair P)).card ≤ F.roots.card +
      charge D b k r h j₀ * (F.roots.card + C * weight P) := by
  have v := count_image (packets J one pack cmp q s f) p
    size (watches_valid g P _) (cost_test J one pack cmp q paths p test)
  refine (J.cover P).trans (Nat.add_le_add_left ?_ _)
  exact (absorb (watches_cost g P card big r) v).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (J.few P) _))

end
end Voronoi.LocalGrid
