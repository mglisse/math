import Voronoi.Axial.Bundle

/-!
# The permitted station range from two transverse proximities
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f g : Frame R3} {i j k l a b c d : Site R3}
variable {O P Q u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {W : Finset (Site R3)}

theorem projected_stations (unit : ‖u‖ = 1) (axis : ‖v‖ = 1) (near : ‖u-v‖ ≤ 1) (x y : ℝ) :
    ‖u-v‖ * |y| ≤ 3*‖x • u - y • v‖ := by
  have e := norm_sub_sq_real u v
  rw [unit,axis] at e
  have p : 0 ≤ inner ℝ u v := by
    linarith only [e,pow_le_pow_left₀ (norm_nonneg _) near 2]
  have w := abs_real_inner_le_norm (x • u - y • v) (u+v)
  have z : ‖u+v‖ ≤ 2 := by linarith only [norm_add_le u v,unit,axis]
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_add_right,
    inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unit,axis,
    real_inner_comm u v] at w
  rw [show x*(1^2+inner ℝ u v)-y*(inner ℝ u v + 1^2) = (x-y)*(1+inner ℝ u v) by ring,
    abs_mul,abs_of_pos (by linarith only [p] : 0 < 1+inner ℝ u v)] at w
  have a : |x-y| ≤ 2*‖x • u-y • v‖ := by
    linarith only [w,mul_le_mul_of_nonneg_left z (norm_nonneg (x • u-y • v)),
      mul_nonneg (abs_nonneg (x-y)) p]
  have b := norm_sub_le (x • u - y • v) ((x-y) • u)
  rw [show x • u - y • v - (x-y) • u = y • (u-v) by module,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,unit] at b
  linarith only [a,b]

theorem Bundle.station (B : Bundle W g η) (h : Near W Q D) (base : Near W O D) :
    η * |inner ℝ g.e (Q-O)| ≤ 12*D := by
  obtain ⟨j,hj,e⟩ := B.max
  rw [← e]
  have v := projected_stations j.unit g.norme (e.le.trans B.small)
    (inner ℝ j.u (Q-O)) (inner ℝ g.e (Q-O))
  have a := norm_sub_le (Q-O-inner ℝ g.e (Q-O) • g.e) (Q-O-inner ℝ j.u (Q-O) • j.u)
  rw [sub_sub_sub_cancel_left] at a
  linarith only [v,a,B.normal h base,h.normal base hj]

theorem Bundle.component (B : Bundle W g η) (h : Near W Q D) (base : Near W O D)
    (unit : ‖u‖ = 1) (perp : inner ℝ g.e u = 0) : |inner ℝ (Q-O) u| ≤ 2*D := by
  have a := abs_real_inner_le_norm (Q-O-inner ℝ g.e (Q-O) • g.e) u
  rw [inner_sub_left,real_inner_smul_left,perp,mul_zero,sub_zero,unit,mul_one] at a
  exact a.trans (B.normal h base)

end
end Voronoi.Axial
