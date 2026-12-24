import Voronoi.Recursive.Stable

/-!
# Counting the parts with one constant rank
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {q₀ j₀ : ℕ}

open Agreement
open Fork
variable {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)}

variable [Nonempty ι] [Fintype α] [Fintype ι]

def perPath (D b k r h j : ℕ) := unitCost D b j 2 * (1+charge D b k r h j)

theorem path_count (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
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
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h) (big : 0 < k)
    (s : Settled F P (cuts k r (h+1))) (f : F.Uniform (grade P a)) :
    F.Cost (treeCost D b k r h j₀) (C * weight P) :=
  Plot.paths (g.branching one pack A) level_mono below_place (narrow one pack cmp q f)
    (fun _ q' => path_count one pack cmp q p test size card big (s.sub q') (f.sub q'))

def combined (D b k r h j l W : ℕ) :=
  let B := (D*2)^2
  let R := treeCost D b k r h j
  colourCost B (Plot.joinCost B W (Plot.series B (Plot.joinCost B R R) (l+1))) r

theorem assuming_flags (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h) (big : 0 < k)
    (flags : ∀ F : Plot (Fork g A), Settled F P (cuts k r (h+1)) →
      (F.flags (grade P) m).card ≤ R*(C*weight P))
    (F : Plot (Fork g A)) :
    F.Cost (combined D b k r h j₀ m R) (C*weight P) :=
  settle (P:=P) (k:=k) (r:=r) (q₀:=h+1) (g.branching one pack A) (fun G _ s =>
    Plot.combine (g.branching one pack A) (ordered P) (flags G s)
      (fun _ r _ f => tree_count one pack cmp q p test size card big (s.sub r) f))

end
end Voronoi.Recursive
