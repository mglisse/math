import Voronoi.Incline.Bundle

/-!
# Selecting the side of the transverse axis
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

/-- Bounds for the three coordinates of the first unit normal.
The sign of the T coordinate remains to be chosen. -/
theorem components :
    4/5 ≤ inner ℝ u f.N ∧ inner ℝ u f.N ≤ 1 ∧
    θ/4 ≤ |inner ℝ u f.T| ∧ |inner ℝ u f.T| ≤ 2*θ ∧
    |inner ℝ u f.e| ≤ 200*C.ε*θ := by
  have p := B₀.pos.trans_le low
  have tiny := mul_le_mul_of_nonneg_right (tiny_angle C) p.le
  have a := norm_sub_le_norm_sub_add_norm_sub u N f.N
  rw [norm_sub_rev N f.N,a₀.angle] at a
  have b := norm_sub_le_norm_sub_add_norm_sub u f.N N
  rw [a₀.angle] at b
  have h : ‖u-f.N‖ ≤ 2*θ := by linarith only [a,north,tiny,p]
  have z : ‖u-f.N‖ ≤ 1/5 := by linarith only [h,small,C.tiny]
  have axial : |inner ℝ u f.e| ≤ 200*C.ε*θ := by
    have d := abs_real_inner_le_norm ((L i).u-f.e) (u-f.N)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,f.eN,sub_zero,a₀.perpendicular,
      real_inner_comm u f.e] at d
    have w := mul_le_mul ((B₀.cap mi).trans B₀.maxSpread) h (norm_nonneg _)
      (by have := C.pos; positivity)
    have v := abs_sub (0-inner ℝ (L i).u f.N) (0-inner ℝ (L i).u f.N-inner ℝ u f.e)
    rw [sub_sub_cancel,zero_sub,abs_neg] at v
    rw [zero_sub] at d
    linarith only [d,w,v,B₀.tilt mi,mul_le_mul_of_nonneg_left low C.pos.le,mul_pos C.pos p]
  have y := abs_real_inner_le_norm (u-f.N) f.T
  rw [inner_sub_left,f.NT,sub_zero,f.normT,mul_one] at y
  have n := abs_real_inner_le_norm u f.N
  rw [a₀.unit,f.normN,one_mul] at n
  exact ⟨by linarith only [z,(abs_le.mp (vertical a₀.unit z)).1],(abs_le.mp n).2,
    by linarith only [horizontal a₀.unit z,axial,north,tiny,b,p],y.trans h,axial⟩

end Observation

def side (f : Frame R3) (b : Bool) := if b then f else opposite f

theorem Bundle.side (B₀ : Bundle C V L f H U) (b : Bool) :
    Bundle C V L (side f b) H U := by
  cases b
  · exact B₀.opposite
  · exact B₀

theorem side_N (f : Frame R3) (b : Bool) : (side f b).N = f.N := by cases b <;> rfl

theorem choose_side (u : R3) (f : Frame R3) :
    ∃ b, 0 ≤ inner ℝ u (side f b).T := by
  rcases le_total 0 (inner ℝ u f.T) with s|s
  · exact ⟨true,s⟩
  exact ⟨false,by change 0 ≤ inner ℝ u (-f.T); rwa [inner_neg_right,neg_nonneg]⟩

end
end Voronoi.Incline
