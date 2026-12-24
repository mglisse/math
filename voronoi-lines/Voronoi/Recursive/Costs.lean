import Voronoi.Recursive.Words

/-!
# Counting all splits with a separate height for the list of depths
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

def expense (D b r h j : ℕ) :=
  combined D b (moment b r) r h j (2*Agreement.need r b) (fee b r h j)

theorem split_count (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h)
    (sub : ∀ e, (A e).Nonempty → e ∈ U) (r : ℕ) :
    Fintype.card (Fork g A) ≤ expense D b r h j₀ * (U.card + C * weight P) := by
  obtain ⟨F,z,t⟩ := whole g A sub
  have x := assuming_flags one pack cmp q p test size card (positive p r)
    (r:=r) (fun _ s => transitions one pack cmp q p test size card s) F
  rw [Plot.Cost,z,card_univ] at x
  exact x.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right t _))

def factor (D b r h j : ℕ) := 1 + expense D b r h j * (D*2)^2

/-- All choices of the depth parameter r work. Increasing r reduces
the rank and agreement losses. The remaining call to the repetition
bound is on lists of at most 2^j₀ distinct levels. -/
theorem occurrence_count (one : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h)
    (sub : ∀ e, (A e).Nonempty → e ∈ U) (r : ℕ) :
    mass univ A ≤ factor D b r h j₀ * (U.card + C * weight P) := by
  have x := split_count one pack cmp q p test size card sub r
  refine (leaves g one pack sub).trans ?_
  rw [factor,add_mul,one_mul,mul_right_comm (expense ..)]
  exact Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_right _ x)

end
end Voronoi.Recursive
