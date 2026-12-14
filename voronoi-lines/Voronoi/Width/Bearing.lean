import Voronoi.Width.Scene

/-!
# An angular observation or a common vertical frame
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {χ : Option ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q k n m b l : ℕ} {S : Sample E χ} {N : E}
variable {p : Polar.Test E q χ} {H K D : ℝ} {i j : Finset S.label}
variable {X : Finset S.label → E} {g : Finset S.label → Finset S.label}

namespace Scene
variable (s : Scene p H S X g)
include s

theorem close (hi : i ∈ S.M) (hj : j ∈ S.M)
    (low : dist (V S X g i) (V S X g j) ≤ cut p * width S i)
    (y) (hy : y ∈ i) :
    Localized (X (g j)) (S.X i) (S.L y) (S.d i) (S.r i) (radius p) := by
  let N := X (g j)
  let Y := (S.L y).normal (S.X i) (S.r i)
  have f : dist Y N ≤ (2*margin p+1)*width S i := by
    linarith only [s.cluster hi hj low,s.edge hi hy,dist_triangle Y (X i) N]
  have pc := s.cap
  unfold radius at pc
  have pm : 0 ≤ margin p := by unfold margin; linarith only [pos_cut p]
  have e : 2*(2*margin p+202) ≤ H := by linarith only [pc,pm]
  have r := S.positive_r i hi
  refine Grouping.localized (s.base.unit _ (s.net.mem _ hj)) r
    (s.base.data.1 _ hi _ hy) ?_ ?_ pm
  · rw [Site.normal_offset _ _ _ r,mul_comm (S.r i)]
    unfold width at f
    rw [← mul_div_assoc,le_div_iff₀ r] at f
    exact f
  · linarith only [s.base.data.2 i hi,mul_le_mul_of_nonneg_right e (S.positive_d i hi).le]

theorem far (hi : i ∈ S.M) (hj : j ∈ S.M) {t : ℝ} (e : t = dist (V S X g i) (V S X g j))
    (small : 100*width S j ≤ t) (wide : cut p * width S i ≤ t)
    (y) (hy : y ∈ i) :
    Grouping.Angle (X (g j)) (S.X i) (S.L y) t (S.r i) p.δ ∧ 4*t ≤ p.δ := by
  have z := s.net.mem j hj
  have pos := positive hi
  have big := mul_le_mul_of_nonneg_right (pos_cut p) pos.le
  have pt : 0 < t := by linarith only [big,wide,pos]
  have f := bearing s.net s.base.unit (fun _ m => positive m) hi hj e
  have m := s.slim i hi _ z
  rw [← dist_eq_norm] at m
  have pc : t ≤ p.δ/4 := by linarith only [f.1,small,wide,m,big,p.pos]
  let Y := (S.L y).normal (S.X i) (S.r i)
  have u : dist Y (X i) ≤ width S i := s.edge hi hy
  have lo : 9*t/10 ≤ dist Y (X (g j)) := by
    linarith only [f.1,dist_triangle_left (X i) (X (g j)) Y,u,small,big,wide,pt]
  have up : dist Y (X (g j)) ≤ 11*t/10 := by
    linarith only [f.2,dist_triangle Y (X i) (X (g j)),u,small,big,wide,pt]
  have r := S.positive_r i hi
  refine ⟨Grouping.angle_of_width (s.base.unit _ z) r pt (by linarith only [pc,p.small])
    p.pos p.small ((S.s.mark _ hi).radius _ hy) ?_ p.enough (s.base.data.1 _ hi _ hy),?_⟩
  · rw [Site.normal_offset _ _ _ r]
    unfold width cut at wide
    rw [← mul_div_assoc,div_le_iff₀ r] at wide
    exact ⟨by linarith only [wide,mul_pos r pt],
      by linarith only [mul_le_mul_of_nonneg_left lo r.le],
      by linarith only [mul_le_mul_of_nonneg_left up r.le]⟩
  · linarith only [pc]

end Scene

end
end Voronoi.Width
