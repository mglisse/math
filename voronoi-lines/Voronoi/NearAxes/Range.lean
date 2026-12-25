import Voronoi.NearAxes.Height

/-!
# From travel lengths to separated open slope intervals
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

theorem Ray.range (h₀ : Ray f c t r X) (g : Fine p c) :
    Polar.slope f.N X ∈ Set.Ioo (t/8) (8*t) := by
  obtain ⟨l,u⟩ := h₀.height g
  obtain ⟨a,b⟩ := h₀.width g
  have pos : 0 < z f.N X := by linarith only [l]
  rw [Set.mem_Ioo,Polar.slope,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_left l h₀.pos.le,
    mul_le_mul_of_nonneg_left u h₀.pos.le,h₀.pos]

theorem Ray.sight (h₀ : Ray f c t r (S.X j)) (g : Fine p c)
    (w : S.Hit j x y) (feet : ∀ l, l = x ∨ l = y → ‖S.Q j l‖ ≤ 10*c*t)
    (lo : A ≤ t/8) (hi : 8*t ≤ C) :
    Sectors.Sight S p f A C j x y := by
  have w₀ : Polar.β S f.N j ∈ Set.Ioo (t/8) (8*t) := h₀.range g
  refine ⟨⟨w,lt_of_lt_of_le (by norm_num) (h₀.height g).1,
    (div_pos h₀.pos (by norm_num)).trans w₀.1,?_,?_⟩,
    ⟨lo.trans_lt w₀.1,w₀.2.trans_le hi⟩,h₀.direction g⟩
  · linarith only [h₀.cap,g.pos,g.mesh,w₀.2]
  intro l m
  have t₀ := mul_le_mul_of_nonneg_right g.mesh h₀.pos.le
  linarith only [feet l m,t₀,mul_le_mul_of_nonneg_left (h₀.width g).1 p.pos.le,mul_pos g.pos h₀.pos]

theorem at_origin (a : Ray f c t r (S.X j-O)) (g : Fine p c)
    (w : S.Hit j x y) (feet : ∀ l, l = x ∨ l = y → dist (S.Q j l) O ≤ 10*c*t)
    (lo : A ≤ t/8) (hi : 8*t ≤ C) :
    Sectors.Sight (here S O) p f A C j x y := by
  have e : (here S O).X j = S.X j-O := by
    change (1:ℝ)⁻¹ • _ = _
    rw [inv_one,one_smul]
  rw [← e] at a
  exact a.sight g ⟨w.mem,w.left,w.right,w.ne⟩
    (fun l h => (S.shift O j l).le.trans (feet l h)) lo hi

end
end Voronoi.NearAxes
