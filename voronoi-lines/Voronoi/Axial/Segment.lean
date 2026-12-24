import Voronoi.Axial.Pose

/-!
# Transporting along a line costs the direction spread times the distance
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set

namespace Pose
variable (P : Pose f c θ ρ t x η)
include P

theorem shift_bound (Q : Pose f c θ r θ y η) (large : 4*r ≤ ρ)
    (hs : s ∈ uIcc (c.station (r • f.V θ y)) (c.station (ρ • f.V t x))) :
    η * |s - c.station (ρ • f.V t x)| ≤ 4*tol*ρ*t := by
  let X := r • f.V θ y
  let Y := ρ • f.V t x
  have v : r*θ ≤ ρ*t := by
    linarith only [mul_le_mul_of_nonneg_right large P.pos.le,
      mul_le_mul_of_nonneg_left P.time.1 P.pr.le,mul_pos Q.pr P.pos]
  have atX : |c.station X| ≤ 2*tol*ρ*t/η := by
    rw [le_div_iff₀ P.ph,mul_comm]
    unfold X
    linarith only [Q.station,mul_le_mul_of_nonneg_left v tol_pos.le]
  have atY : |c.station Y| ≤ 2*tol*ρ*t/η := by
    rw [le_div_iff₀ P.ph,mul_comm]
    exact P.station
  have h : |s| ≤ 2*tol*ρ*t/η :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp atX) (abs_le.mp atY) hs)
  rw [le_div_iff₀ P.ph] at h
  linarith only [h,P.station,mul_le_mul_of_nonneg_left
    (abs_sub s (c.station (ρ • f.V t x))) P.ph.le]

theorem normal_coord (unit : ‖u‖ = 1) (perp : inner ℝ f.e u = 0)
    (small : η*|s| ≤ 4*tol*ρ*t) :
    |inner ℝ (ρ • f.V t x + s • c.u) u - ρ*inner ℝ (f.V t x) u| ≤ 4*tol*ρ*t := by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,add_sub_cancel_left,abs_mul]
  have a := abs_real_inner_le_norm (c.u-f.e) u
  rw [inner_sub_left,perp,sub_zero,unit,mul_one] at a
  exact (mul_le_mul_of_nonneg_left (a.trans P.near) (abs_nonneg s)).trans
    ((mul_comm _ _).le.trans small)

theorem axial_coord (small : η*|s| ≤ 4*tol*ρ*t) :
    η*|inner ℝ (ρ • f.V t x + s • c.u) f.e| ≤ 5*tol*ρ*t := by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,f.Ve]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) P.ph.le).trans ?_
  have h := abs_real_inner_le_norm c.u f.e
  rw [c.unit,f.norme,one_mul] at h
  rw [abs_mul,abs_mul,abs_of_pos P.pr]
  linarith only [small,mul_le_mul_of_nonneg_left h (mul_nonneg P.ph.le (abs_nonneg s)),
    mul_le_mul_of_nonneg_left P.width P.pr.le]

/-- At every point of the station segment we still have the angular
chart, with extra room for all three sites. -/
theorem chart_move (small : η*|s| ≤ 4*tol*ρ*t) :
    ∃ r v w : ℝ, ρ • f.V t x + s • c.u = point f v r w ∧
      Strip v r w η (100*tol) ∧ v ∈ Icc (θ/4) (4*θ) ∧ ρ*t/2 ≤ r*v := by
  let Z := ρ • f.V t x + s • c.u
  let H := inner ℝ Z f.N
  let D := inner ℝ Z f.T
  have hn := P.normal_coord f.normN f.eN small
  have ht := P.normal_coord f.normT f.eT small
  rw [f.VN,mul_one,abs_le] at hn
  rw [f.VT,abs_le] at ht
  unfold tol at hn ht
  have h1 : 9*ρ/10 ≤ H := by
    unfold H Z
    linarith only [hn.1,P.pr,mul_le_mul_of_nonneg_left P.ht P.pr.le]
  have h2 : H ≤ 11*ρ/10 := by
    unfold H Z
    linarith only [hn.2,P.pr,mul_le_mul_of_nonneg_left P.ht P.pr.le]
  have ph : 0 < H := by linarith only [h1,P.pr]
  have d1 : 9*ρ*t/10 ≤ D := by unfold D Z; linarith only [ht.1,mul_pos P.pr P.pt]
  have d2 : D ≤ 11*ρ*t/10 := by unfold D Z; linarith only [ht.2,mul_pos P.pr P.pt]
  have h : D/H ∈ Icc (θ/4) (4*θ) := by
    constructor
    · rw [le_div_iff₀ ph]
      linarith only [d1,mul_le_mul_of_nonneg_right h2 P.pos.le,
        mul_le_mul_of_nonneg_left P.time.1 P.pr.le,mul_pos P.pr P.pos]
    · rw [div_le_iff₀ ph]
      linarith only [d2,mul_le_mul_of_nonneg_right h1 P.pos.le,
        mul_le_mul_of_nonneg_left P.time.2 P.pr.le,mul_pos P.pr P.pos]
  refine ⟨H,D/H,inner ℝ Z f.e,?_,⟨by linarith only [h.1,P.pos],h.2.trans P.size,ph,P.ph,
    P.cap.trans (by norm_num [tol]),by norm_num [tol],?_⟩,h,?_⟩
  · have eq := f.coordinates (X:=Z) rfl ph
    rw [← chart,mul_div_cancel₀ _ ph.ne'] at eq
    exact eq
  · rw [mul_assoc (100*tol),mul_div_cancel₀ _ ph.ne']
    have u := P.axial_coord small
    change η*|inner ℝ Z f.e| ≤ _ at u
    unfold tol at u ⊢
    linarith only [d1,u,mul_pos P.pr P.pt]
  · rw [mul_div_cancel₀ _ ph.ne']
    linarith only [d1,mul_pos P.pr P.pt]

end Pose

end
end Voronoi.Axial
