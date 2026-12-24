import Voronoi.Incline.Side

/-!
# Reading the actual slope at either contact
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

namespace Observation
variable (a₀ : Observation V L O N i j C.ε H X u r θ)
variable (B₀ : Bundle C V L f H U) (mi : i ∈ V)
variable (small : θ ≤ C.ε) (low : H ≤ θ) (north : ‖f.N-N‖ ≤ C.ε*θ)
include a₀ B₀ mi small low north
variable (right : 0 ≤ inner ℝ u f.T)
include right

theorem coordinates (m : k = i ∨ k = j) :
    ∃ t x ρ, Departure.Ray f (L k) X t x ρ ∧ |x| ≤ accuracy*t ∧
      θ/16 ≤ t ∧ t ≤ 8*θ ∧ r*θ ≤ 8*ρ*t := by
  let R := (L k).residual X
  have p := B₀.pos.trans_le low
  obtain ⟨l,h,d,v,b⟩ := a₀.components B₀ mi small low north
  rw [abs_of_nonneg right] at d v
  have a (z : R3) (hz : ‖z‖ = 1) :
      |inner ℝ R z-r*inner ℝ u z| ≤ C.ε*r*θ := by
    rw [← real_inner_smul_left,← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [hz,mul_one]
      exact (a₀.perturb m C.pos B₀.pos).trans
        (mul_le_mul_of_nonneg_left low (mul_pos C.pos a₀.pos).le))
  have tiny := mul_le_mul_of_nonneg_right (tiny_angle C) (mul_pos a₀.pos p).le
  have vert := abs_le.mp (a f.N f.normN)
  have hor := abs_le.mp (a f.T f.normT)
  have r0 := a₀.pos
  have b0 := mul_pos r0 p
  have f0 : r*θ ≤ r := mul_le_of_le_one_right r0.le (by linarith only [small,C.tiny])
  have y : r/2 ≤ inner ℝ R f.N ∧ inner ℝ R f.N ≤ 2*r := by
    constructor <;> linarith only [vert.1,vert.2,tiny,r0,f0,
      mul_le_mul_of_nonneg_left l r0.le,mul_le_mul_of_nonneg_left h r0.le]
  have z : r*θ/8 ≤ inner ℝ R f.T ∧ inner ℝ R f.T ≤ 4*r*θ := by
    constructor <;> linarith only [hor.1,hor.2,tiny,b0,
      mul_le_mul_of_nonneg_left d r0.le,mul_le_mul_of_nonneg_left v r0.le]
  have ph := (half_pos r0).trans_le y.1
  have T₀ := div_pos (by linarith only [b0,z.1] : 0 < inner ℝ R f.T) ph
  have narrow : |inner ℝ R f.e / inner ℝ R f.N| ≤
      accuracy*(inner ℝ R f.T / inner ℝ R f.N) := by
    rw [abs_div,abs_of_pos ph,← mul_div_assoc,div_le_div_iff_of_pos_right ph]
    have w := abs_add_le (inner ℝ R f.e-r*inner ℝ u f.e) (r*inner ℝ u f.e)
    rw [sub_add_cancel,abs_mul,abs_of_pos r0] at w
    linarith only [w,a f.e f.norme,mul_le_mul_of_nonneg_left b r0.le,
      mul_le_mul_of_nonneg_left z.1 accurate.le,
      mul_le_mul_of_nonneg_right C.small b0.le,mul_pos C.pos b0]
  refine ⟨_,_,_,⟨ph,narrow.trans (mul_le_mul_of_nonneg_right Departure.tiny T₀.le),
    f.coordinates rfl ph⟩,narrow,?_,?_,?_⟩
  · rw [le_div_iff₀ ph]
    linarith only [z.1,mul_le_mul_of_nonneg_left y.2 p.le]
  · rw [div_le_iff₀ ph]
    linarith only [z.2,mul_le_mul_of_nonneg_left y.1 p.le]
  · rw [mul_assoc,mul_div_cancel₀ _ ph.ne']
    linarith only [z.1]

end Observation

end
end Voronoi.Incline
