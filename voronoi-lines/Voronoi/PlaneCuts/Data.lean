import Voronoi.PlaneCuts.Lists

/-!
# Replacing the original cuts without changing any realized order
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {α β ι : Type} {v w : α → β} {S : Finset α} {x y : ℝ} {e f : α}
variable {n m k h : ℕ} {a : Layer v w R3} {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ}
variable {C : Choices (possible (n:=4)) n m}

variable [LinearOrder α]

variable [Fintype α] {i : ι} {z : α → ℝ}

def data (C : Choices (possible (n:=4)) n m) (R : ι → Layer v w R3)
    (size : (Fintype.card α)^2 ≤ 2^h) : Cut.Data α ι h where
  P i := (R i).tracks.before
  tournament := (Tracks.data (fun i => (R i).tracks) size).tournament
  p i := place C (R i)
  A i := univ.image (place C (R i))
  mem _ _ := mem_image_of_mem _ (mem_univ _)
  size _ := card_image_le.trans (by rw [card_univ,Fintype.card_prod,← sq]; exact size)

theorem realize (C : Choices (possible (n:=4)) n m) (size : (Fintype.card α)^2 ≤ 2^h)
    (l : ∀ ⦃e f⦄, e ∈ S → f ∈ S → e ≠ f → z e ∈ (R i).tracks.values e f) :
    Cut.Realizes (data C R size) S i z := by
  constructor
  · intro e f a b p
    have ne := (R i).tracks.unequal e f p
    exact Tracks.consistent (l a b ne) (l b a ne.symm) p
  intro e f a b ne
  exact sides C (l a b ne) (l b a ne.symm) ne

end
end Voronoi.PlaneCuts
