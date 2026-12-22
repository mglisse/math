import Voronoi.Guard.Cap

/-!
# Bounds from a small diameter and concentration of the normals
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

open ContactOrder

namespace Patch
variable (w : Patch A H S)
include w

theorem slim (hi : i ∈ S.M) : 4000*S.d i ≤ S.r i :=
  (mul_le_mul_of_nonneg_right w.high (S.positive_d _ hi).le).trans (w.tiny i hi).le

theorem small (p : Pose S i) (hx : x ∈ i) : 10*‖S.Q i x‖ ≤ S.r i := by
  linarith only [w.slim p.mem,p.pd,p.size x hx]

theorem length (p : Pose S i) : ‖S.X i‖ ≤ 2*S.r i ∧ S.r i ≤ 2*‖S.X i‖ := by
  have b := abs_le.mp (radius_gap p)
  constructor <;> linarith only [b.1,b.2,w.slim p.mem,p.pd]

theorem close (p : Pose S i) (hj : j ∈ S.M) (hy : y ∈ j) (v : 10*‖S.Q j y‖ ≤ S.r j) :
    ‖view S i-view S j‖ ≤ 1 := by
  obtain ⟨x,hx,_,_,_⟩ := (S.s.mark _ p.mem).attained
  have a := (view_normal p.mem hx (w.small p hx)).2.1
  have b := (view_normal hj hy v).2.1
  rw [norm_sub_rev] at b
  linarith only [a,b,w.cap _ p.mem _ hx _ hj _ hy,
    norm_sub_le_norm_sub_add_norm_sub (view S i) (normal S i x) (view S j),
    norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j y) (view S j)]

theorem window (p : Positioned S) : Nearby.Window A H S := by
  have pose (i) (m : i ∈ S.M) := distant p m (by linarith only [w.high] : 201 ≤ H) (w.tiny _ m)
  refine ⟨⟨p,w.tiny⟩,pose,w.turn,?_⟩
  intro i hi j hj
  obtain ⟨y,hy,_,_,_⟩ := (S.s.mark _ hj).attained
  exact w.close (pose _ hi) hj hy (w.small (pose _ hj) hy)

end Patch

/-- Smaller patch i with comparable center length and almost unchanged view.
Here s denotes the large patch and j will denote a possible intruder. -/
structure Pair (S : Sample R3 χ) (J ρ : ℝ) (i s : Finset S.label) : Prop where
  left : Pose S i
  right : Pose S s
  first : ‖S.X i‖ ≤ J*‖S.X s‖
  second : ‖S.X s‖ ≤ J*‖S.X i‖
  near : S.d i ≤ ρ*S.d s
  cone : ‖view S i-view S s‖ ≤ ρ*aperture S s

theorem Pair.within {h : F ⊆ S.M} (a : Pair (S.within F h) J ρ i s) : Pair S J ρ i s :=
  ⟨⟨h a.left.mem,a.left.length,a.left.size⟩,⟨h a.right.mem,a.right.length,a.right.size⟩,
    a.first,a.second,a.near,a.cone⟩

theorem Pair.comparable (a : Pair S J ρ i s) (w : Patch A H S) (p : 0 < J) :
    S.r i ≤ 4*J*S.r s ∧ S.r s ≤ 4*J*S.r i := by
  have x := w.length a.left
  have y := w.length a.right
  constructor
  · linarith only [x.2,a.first,mul_le_mul_of_nonneg_left y.1 p.le]
  linarith only [y.2,a.second,mul_le_mul_of_nonneg_left x.1 p.le]

end
end Voronoi.Guard
