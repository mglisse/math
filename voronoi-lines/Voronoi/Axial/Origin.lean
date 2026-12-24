import Voronoi.Axial.Ray

/-!
# Recovering the full angular chart from transverse distance alone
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

structure Seen (W : Finset (Site R3)) (f g : Frame R3) (O X Q : R3)
    (θ η δ r t : ℝ) : Prop where
  bundle : Bundle W g η
  cap : η ≤ 2*δ
  tilt : Tilt f g θ δ
  ray : Ray f X Q r t
  order : θ ≤ t
  base : Near W O (δ*r*t)
  near : Near W Q (δ*r*t)

namespace Seen
variable (M₀ : Seen W f g O X Q θ η δ r t)
include M₀

theorem coordinate (unit : ‖u‖ = 1) (perp : inner ℝ g.e u = 0) :
    |inner ℝ (X-O) u - inner ℝ (X-Q) u| ≤ 2*(δ*r*t) := by
  rw [← inner_sub_left,sub_sub_sub_cancel_left]
  exact M₀.bundle.component M₀.near M₀.base unit perp

theorem height : r/2 ≤ inner ℝ (X-O) g.N ∧ inner ℝ (X-O) g.N ≤ 2*r := by
  have a := M₀.coordinate g.normN g.eN
  have b := M₀.ray.north M₀.tilt M₀.order g.normN
  rw [g.NN,mul_one] at b
  have u := mul_le_mul_of_nonneg_right M₀.tilt.tiny (mul_pos M₀.ray.pr M₀.ray.pt).le
  have v := mul_le_mul_of_nonneg_left M₀.ray.small M₀.ray.pr.le
  unfold tol at u
  rw [abs_le] at a b
  constructor <;> linarith only [a.1,a.2,b.1,b.2,u,v,M₀.ray.pr]

theorem horizontal : r*t/8 ≤ inner ℝ (X-O) g.T ∧ inner ℝ (X-O) g.T ≤ 4*r*t := by
  have a := M₀.coordinate g.normT g.eT
  have b := M₀.ray.north M₀.tilt M₀.order g.normT
  rw [g.NT,mul_zero,sub_zero] at b
  have c := M₀.ray.right M₀.tilt M₀.order
  have p := mul_pos M₀.ray.pr M₀.ray.pt
  have u := mul_le_mul_of_nonneg_right M₀.tilt.tiny p.le
  unfold tol at u
  rw [abs_le] at a b
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c,p,u]

theorem axial : η*|inner ℝ (X-O) g.e| ≤ 18*δ*r*t := by
  have a := M₀.ray.north M₀.tilt M₀.order g.norme
  rw [g.Ne,mul_zero,sub_zero] at a
  have b := M₀.bundle.station M₀.near M₀.base
  rw [real_inner_comm] at b
  rw [show X-O = X-Q+(Q-O) by abel,inner_add_left]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) M₀.bundle.pos.le).trans ?_
  linarith only [b,mul_le_mul_of_nonneg_left a M₀.bundle.pos.le,
    mul_le_mul_of_nonneg_right M₀.cap (mul_pos M₀.ray.pr M₀.ray.pt).le]

theorem coords :
    ∃ ρ u x : ℝ, X-O = ρ • g.V u x ∧ 0 < ρ ∧ u ∈ Icc (t/16) (8*t) ∧
      |η*x| ≤ 1000*δ*u ∧ ∀ i ∈ W, ‖(i.inUnits O 1).p‖ ≤ 1000*δ*ρ*u := by
  let H := inner ℝ (X-O) g.N
  let D := inner ℝ (X-O) g.T
  have ph : 0 < H := (half_pos M₀.ray.pr).trans_le M₀.height.1
  have size := mul_le_mul_of_nonneg_left M₀.horizontal.1 M₀.tilt.pd.le
  have v := mul_pos (mul_pos M₀.tilt.pd M₀.ray.pr) M₀.ray.pt
  refine ⟨H,D/H,inner ℝ (X-O) g.e/H,g.coordinates rfl ph,ph,⟨?_,?_⟩,?_,?_⟩
  · rw [le_div_iff₀ ph]
    unfold D H
    linarith only [M₀.horizontal.1,mul_le_mul_of_nonneg_left M₀.height.2 M₀.ray.pt.le]
  · rw [div_le_iff₀ ph]
    unfold D H
    linarith only [M₀.horizontal.2,mul_le_mul_of_nonneg_left M₀.height.1 M₀.ray.pt.le]
  · rw [abs_mul,abs_div,abs_of_pos ph,abs_of_pos M₀.bundle.pos,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff_of_pos_right ph]
    unfold D
    linarith only [size,v,M₀.axial]
  · intro i hi
    rw [mul_assoc (1000*δ),mul_div_cancel₀ _ ph.ne']
    unfold D
    linarith only [size,v,M₀.base.offset hi]

end Seen

end
end Voronoi.Axial
