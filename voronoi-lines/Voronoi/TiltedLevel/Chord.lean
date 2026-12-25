import Voronoi.TiltedLevel.Power

/-!
# Supporting an interpolated point at the slicing height
-/

namespace Voronoi.TiltedLevel

open Finset Exponent Exponent.Mixed CenterSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

structure Support (A : α → Site E) (B : β → Site E) (i : α) (j : β)
    (f : Frame E) (O : E) (L : ℝ) (P X : E) : Prop where
  win : Win A B i j X
  high : L/4 < up f O X
  inside : lift f O L P ≤ L^2
  atLevel : plane f O L X ((A i).score X) P = L^2
  strict : ∀ {k l Y}, i ≠ k → j ≠ l → Win A B k l Y →
    plane f O L Y ((A k).score Y) P < L^2

theorem Support.flip (p : Support A B i j f O L P X) :
    Support B A j i f O L P X := by
  refine ⟨CenterSlice.flip p.win,p.high,p.inside,?_,?_⟩
  · rw [← p.win.tie,p.atLevel]
  intro l k Y d e g
  rw [← (CenterSlice.flip g).tie]
  exact p.strict e d (CenterSlice.flip g)

theorem chord (p : Win A B i j X) (hi : L/4 < up f O X)
    (a : 0 ≤ t) (b : t ≤ 1) (h : t*lift f O L ((A i).foot X)+(1-t)*lift f O L ((B j).foot X) = L^2) :
    Support A B i j f O L (mix ((A i).foot X) ((B j).foot X) t) X := by
  refine ⟨p,hi,(mix_bound a b _ _).trans_eq h,?_,?_⟩
  · rw [plane_mix,plane_foot,p.tie,plane_foot,h]
  intro k l Y d e g
  have r := plane_lt f O L Y (g.left _ d.symm) X
  have s := plane_lt f O L Y (g.right _ e.symm) X
  rw [← g.tie] at s
  rw [plane_mix,← h]
  rcases a.eq_or_lt with ht|ht
  · simpa [←ht] using s
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left r ht)
    (mul_le_mul_of_nonneg_left s.le (sub_nonneg.mpr b))

end
end Voronoi.TiltedLevel
