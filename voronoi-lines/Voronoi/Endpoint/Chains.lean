import Voronoi.Endpoint.Watches

/-!
# Counting all splits on portions with one fixed chain
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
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

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

def perPath (D b C d h : ℕ) := fixedCost D b C h * (1+Route.price D b C d h)

theorem path_count (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (big : h ≤ 2^d)
    (s : Stable F P d) (f : F.Uniform (grade P a)) (r : F.Paths) :
    F.Cost (perPath D b C d h) (weight P) := by
  obtain ⟨J⟩ := route r
  have x := J.images k pack cmp q p test size card big s f r
  apply (fixed_pairs k pack cmp q p test size F.nodes).trans
  rw [perPath,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add_right x _).trans_eq (by ring))

def treeCost (D b C d h : ℕ) := Plot.series ((D*2)^2) (perPath D b C d h) (D*2)

theorem tree_count (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (big : h ≤ 2^d)
    (s : Stable F P d) (f : F.Uniform (grade P a)) :
    F.Cost (treeCost D b C d h) (weight P) :=
  Plot.paths (g.branching k pack A) level_mono below_place (narrow k pack cmp q f)
    (fun _ r => path_count k pack cmp q p test size card big (s.sub r) (f.sub r))

def total (D b C d h l W : ℕ) :=
  let B := (D*2)^2
  let R := treeCost D b C d h
  Plot.series B (Plot.joinCost B W (Plot.series B (Plot.joinCost B R R) (l+1))) 2

/-- Only the cost of the selected transitions remains. -/
theorem assuming_flags (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (big : h ≤ 2^d)
    (flags : ∀ F : Plot (Fork g A), Stable F P d → (F.flags (grade P) m).card ≤ R*weight P)
    (F : Plot (Fork g A)) : F.Cost (total D b C d h m R) (weight P) :=
  by_status (P := P) (d := d) (g.branching k pack A) (fun G _ s =>
    Plot.combine (g.branching k pack A) (ordered P) (flags G s)
      (fun _ r _ f => tree_count k pack cmp q p test size card big (s.sub r) f))

end Fork

end
end Voronoi.Endpoint
