import Voronoi.Overlay.Test

/-!
# Changing the minimum gap and the coordinates on the marks
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

variable [MetricSpace E] [MetricSpace F]

def weaken (A : Annuli b J) (p : K ≤ J) : Annuli b K where
  core := A.core
  lo := A.lo
  hi := A.hi
  core_pos := A.core_pos
  lo_pos := A.lo_pos
  valid := A.valid
  near k := (mul_le_mul_of_nonneg_right p A.core_pos.le).trans (A.near k)
  gaps i _ x := (mul_le_mul_of_nonneg_right p (A.hi_pos i).le).trans (A.gaps x)

theorem Test.gap (p : Test M u b K C) (h : K ≤ J) : Test M u b J C :=
  fun i m A H w => p i m (weaken A h) H w

theorem Test.isometry (p : Test M u b K C)
    (h : ∀ i ∈ M, ∀ j ∈ M, dist (v i) (v j) = dist (u i) (u j)) :
    Test M v b K C := by
  intro i m A H w
  refine p i m A H ?_
  intro e t
  obtain ⟨⟨j,l,x⟩,s⟩ := w e t
  refine ⟨⟨j,l,?_⟩,?_⟩
  · rwa [←h j (mem_occurrences.mp l).1 _ m]
  intro k
  obtain ⟨r,y,d⟩ := s k
  exact ⟨r,y,by rwa [←h r (mem_occurrences.mp y).1 _ m]⟩

end
end Voronoi.Overlay
