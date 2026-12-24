import Voronoi.Overlay.Changes

/-!
# A common dilation preserves the test
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem distance (p : 0 < a) (x y : E) : dist (a • x) (a • y) = a * dist x y := by
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos p,dist_eq_norm]

def divide (A : Annuli b K) (p : 0 < a) : Annuli b K where
  core := A.core/a
  lo i := A.lo i/a
  hi i := A.hi i/a
  core_pos := div_pos A.core_pos p
  lo_pos _ := div_pos (A.lo_pos _) p
  valid _ := div_le_div_of_nonneg_right (A.valid _) p.le
  near k := by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (A.near k) p.le
  gaps _ _ x := by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (A.gaps x) p.le

theorem Test.dilate (t : Test M u b K C) (p : 0 < a) :
    Test M (fun i => a • u i) b K C := by
  intro i m A H w
  refine t i m (divide A p) H ?_
  intro e l
  obtain ⟨⟨j,r,h⟩,s⟩ := w e l
  refine ⟨⟨j,r,(le_div_iff₀' p).mpr ?_⟩,?_⟩
  · rwa [←distance p]
  intro k
  obtain ⟨x,y,d⟩ := s k
  rw [distance p] at d
  exact ⟨x,y,(div_le_iff₀' p).mpr d.1,(le_div_iff₀' p).mpr d.2⟩

end
end Voronoi.Overlay
