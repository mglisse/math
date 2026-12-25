import Voronoi.LocalGrid.Test

/-!
# Repeating a pair of fixed chains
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

omit [Fintype α] in
theorem pair_limit (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C) (T : Finset (Fork g A)) :
    LocalWindows.Test id (appear T (pair P) level) (T.image (pair P)) b C := by
  apply limit k pack cmp p test (fun u _ => own_pair q u)
  intro t z w x y l e
  apply side_ext
  intro a
  have c := congrArg (side a) e
  rw [g.square_side,g.square_side] at c
  have d := congrArg (side a) l
  rw [side_label,side_label] at d
  refine (fixed_square q x a).symm.trans (Eq.trans ?_ (fixed_square q y a))
  unfold Grid.spot at c
  rw [d] at c ⊢
  rw [Grid.tag,Grid.tag,g.same_bin P c]

end
end Voronoi.LocalGrid
