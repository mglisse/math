import Voronoi.BoxAngles.Dilations

/-!
# The same angular window at every positive radius
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

/-- We scale the inequalities only. The sites and the recorded hit
remain in their original units. -/
theorem normalize (h₀ : NearAxes.Ray f c t 1 (r • S.X j)) (pr : 0 < r)
    (g : NearAxes.Fine p c) (w : S.Hit j x y)
    (feet : ∀ l, l = x ∨ l = y → r*‖S.Q j l‖ ≤ 10*c*t)
    (lo : A ≤ t/8) (hi : 8*t ≤ C) :
    Sectors.Sight S p f A C j x y := by
  have v := h₀.range g
  rw [scale_slope _ _ pr] at v
  have w₀ : Polar.β S f.N j ∈ Set.Ioo (t/8) (8*t) := v
  have high := (h₀.height g).1
  rw [scale_height] at high
  have dir := h₀.direction g
  rw [scale_ray _ _ pr] at dir
  refine ⟨⟨w,pos_of_mul_pos_right (by linarith only [high] :
    0 < r * z f.N (S.X j)) pr.le,(div_pos h₀.pos (by norm_num)).trans w₀.1,?_,?_⟩,
    ⟨lo.trans_lt w₀.1,w₀.2.trans_le hi⟩,dir⟩
  · linarith only [h₀.cap,g.pos,g.mesh,w₀.2]
  intro l m
  have low := (h₀.width g).1
  rw [scale_width _ _ pr] at low
  apply (mul_le_mul_iff_right₀ pr).mp
  linarith only [feet l m,mul_le_mul_of_nonneg_right g.mesh h₀.pos.le,
    mul_le_mul_of_nonneg_left low p.pos.le,mul_pos g.pos h₀.pos]

theorem translated (h₀ : NearAxes.Ray f c t 1 (r • (S.X j-O))) (pr : 0 < r)
    (g : NearAxes.Fine p c) (w : S.Hit j x y)
    (feet : ∀ l, l = x ∨ l = y → r*dist (S.Q j l) O ≤ 10*c*t)
    (lo : A ≤ t/8) (hi : 8*t ≤ C) :
    Sectors.Sight (here S O) p f A C j x y := by
  have e : (here S O).X j = S.X j-O := by
    change (1:ℝ)⁻¹ • _ = _
    rw [inv_one,one_smul]
  rw [← e] at h₀
  refine normalize h₀ pr g ⟨w.mem,w.left,w.right,w.ne⟩ ?_ lo hi
  intro l m
  change r * ‖(here S O).Q j l‖ ≤ _
  rw [S.shift]
  exact feet l m

end
end Voronoi.BoxAngles
