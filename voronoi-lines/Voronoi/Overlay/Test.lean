import Voronoi.Orders.Spatial
import Voronoi.Exponent.MarkFibers
import Voronoi.Exponent.Recenter

/-!
# An annulus test for a point attached to each mark
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

variable [MetricSpace E]

/-- At every center supplied by a mark, any set of pairs that all
return in the same annuli has small weighted size. -/
def Test (M : Finset (Finset α)) (u : Finset α → E) (b : ℕ) (K : ℝ) (C : ℕ) : Prop :=
  ∀ i ∈ M, ∀ A : Annuli b K, ∀ H : Finset (α × α),
    (∀ e ∈ H, A.record (occurrences M) u i e.1 e.2) → Cheap H C

theorem test (size : (univ : Finset α).card ≤ 2^q)
    (s : ∀ i ∈ M, ∀ A : Annuli b K, Sparse univ (A.record (occurrences M) u i) q C) :
    Test M u b K (Orders.density C) :=
  fun i m A _ => Orders.cheap (s i m A) size

theorem Test.sub (p : Test M u b K C) (h : N ⊆ M) : Test N u b K C := by
  intro i m A H w
  refine p i (h m) A H ?_
  intro e t
  obtain ⟨⟨j,l,x⟩,s⟩ := w e t
  refine ⟨⟨j,occurrences_sub h _ l,x⟩,?_⟩
  intro k
  obtain ⟨r,y,d⟩ := s k
  exact ⟨r,occurrences_sub h _ y,d⟩

theorem Test.raise (p : Test M u b K C) (h : C ≤ L) : Test M u b K L :=
  fun i m A H w f => (p i m A H w f).trans (Nat.mul_le_mul_right _ h)

end
end Voronoi.Overlay
