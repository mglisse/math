import Voronoi.LocalGrid.Watches

/-!
# Counting portions of the split tree with one chain fixed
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

def perPath (D b k r h j : ℕ) := unitCost D b j 2 * (1+charge D b k r h j)

theorem path_count (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h) (big : 0 < k)
    (s : Settled F P (cuts k r (h+1))) (f : F.Uniform (grade P a)) (paths : F.Paths) :
    F.Cost (perPath D b k r h j₀) (C * weight P) := by
  obtain ⟨J⟩ := route paths
  have x := images J one pack cmp q p test size card big s f paths
  apply (pairs one pack cmp q p test size F.nodes).trans
  rw [perPath,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add_right x _).trans_eq (by ring))

def treeCost (D b k r h j : ℕ) := Plot.series ((D*2)^2) (perPath D b k r h j) (D*2)

theorem tree_count (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h) (big : 0 < k)
    (s : Settled F P (cuts k r (h+1))) (f : F.Uniform (grade P a)) :
    F.Cost (treeCost D b k r h j₀) (C * weight P) :=
  Plot.paths (g.branching one pack A) level_mono below_place (narrow one pack cmp q f)
    (fun _ q' => path_count one pack cmp q p test size card big (s.sub q') (f.sub q'))

end
end Voronoi.LocalGrid
