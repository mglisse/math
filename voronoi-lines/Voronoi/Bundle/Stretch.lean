import Voronoi.Transverse.Angles
import Voronoi.Exponent.HeightError

/-!
# Stretching the perpendicular directions only
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

open Height

def stretch (N : R3) (θ : ℝ) (X : R3) : R3 × R3 := (X,θ⁻¹ • Height.h N X)

theorem measured (p : 0 < θ) (X Y : R3) :
    dist (stretch N θ X) (stretch N θ Y) =
      max (dist X Y) (θ⁻¹ * ‖Height.h N (X-Y)‖) := by
  rw [stretch,stretch,Prod.dist_eq]
  dsimp only
  rw [dist_eq_norm (θ⁻¹ • _),← smul_sub,← map_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]

theorem expanded (p : 0 < θ) (X Y : R3) :
    dist X Y ≤ dist (stretch N θ X) (stretch N θ Y) := by
  rw [measured p]
  exact le_max_left _ _

theorem perpendicular (p : 0 < θ) (X Y : R3) :
    ‖Height.h N (X-Y)‖ ≤ θ * dist (stretch N θ X) (stretch N θ Y) := by
  rw [← inv_mul_le_iff₀ p,measured p]
  exact le_max_right _ _

theorem horizontal_direction (n : ‖N‖ = 1) (U : R3) :
    ‖Height.h N U‖ ≤ ‖U-N‖ := by
  have z := h_bound n (U-N)
  have f : Height.h N N = 0 := by
    rw [horizontal,alt,real_inner_self_eq_norm_sq,n,one_pow,one_smul,sub_self]
  rwa [map_sub,f,sub_zero] at z

theorem projection (n : ‖N‖ = 1) (u₀ : ‖U‖ = 1) (X : R3) :
    ‖Height.h N X‖ ≤ ‖Height.h U X‖ + ‖N-U‖*‖X‖ := by
  have v := norm_add_le (Height.h N (Height.h U X)) (Height.h N (z U X • U))
  rw [← map_add,Height.split,map_smul,norm_smul,Real.norm_eq_abs] at v
  have g := mul_le_mul (z_bound u₀ X) (horizontal_direction n U)
    (norm_nonneg _) (norm_nonneg _)
  rw [norm_sub_rev U N] at g
  linarith only [v,g,h_bound n (Height.h U X)]

theorem offset (a : Site R3) (X : R3) :
    Height.h a.u (a.foot X) = a.p := by
  have e : z a.u (a.foot X) = a.station X := a.station_at _
  rw [horizontal,e,Site.foot,Site.atStation,add_sub_cancel_right]

theorem near_offset (p : 0 < θ) (n₀ : ‖N‖ = 1) (a : Site R3) (near : ‖a.u-N‖ ≤ θ) (X : R3)
    (b : dist (stretch N θ (a.foot X)) (stretch N θ 0) ≤ r) :
    ‖a.p‖ ≤ 2*θ*r := by
  have j := projection a.unit n₀ (a.foot X)
  rw [offset] at j
  have g := (perpendicular (N:=N) p (a.foot X) 0).trans (mul_le_mul_of_nonneg_left b p.le)
  rw [sub_zero] at g
  have w := (expanded (N:=N) p _ _).trans b
  rw [dist_zero_right] at w
  linarith only [j,g,mul_le_mul near w (norm_nonneg _) p.le]

theorem station_step (a : Site R3) (p : 0 < θ) (n₀ : ‖N‖ = 1) (near : ‖a.u-N‖ ≤ θ)
    (X Y : R3) :
    dist (stretch N θ (a.foot X)) (stretch N θ (a.foot Y)) =
      dist (a.foot X) (a.foot Y) := by
  rw [measured p,max_eq_left_iff,inv_mul_le_iff₀ p,dist_eq_norm]
  have eq : a.foot X - a.foot Y = (a.station X-a.station Y) • a.u := by
    rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,sub_smul]
  rw [eq,map_smul,norm_smul,norm_smul,a.unit,mul_one,mul_comm θ]
  exact mul_le_mul_of_nonneg_left ((horizontal_direction n₀ _).trans near) (norm_nonneg _)

theorem translate (p : 0 < θ) (X Y V : R3) :
    dist (stretch N θ (X-V)) (stretch N θ (Y-V)) =
      dist (stretch N θ X) (stretch N θ Y) := by
  rw [measured p,measured p,dist_sub_right,sub_sub_sub_cancel_right]

/-- A stretched chord is accounted for by its two ordinary radii or
by a transverse displacement between the supporting lines. -/
theorem stretched_chord (A B : Site R3) (p : 0 < θ) (n₀ : ‖N‖ = 1) (X : R3)
    (a : ‖A.u-N‖ ≤ θ) (b : ‖B.u-N‖ ≤ θ) :
    θ * dist (stretch N θ (A.foot X)) (stretch N θ (B.foot X)) ≤
      ‖A.p-B.p‖ + θ*(‖A.foot X‖+‖B.foot X‖) := by
  rw [measured p,mul_max_of_nonneg _ _ p.le,max_le_iff]
  constructor
  · rw [dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) p.le).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  rw [mul_inv_cancel_left₀ p.ne']
  have c (U : Site R3) (e : ‖U.u-N‖ ≤ θ) :
      ‖Height.h N (U.station X • U.u)‖ ≤ θ*‖U.foot X‖ := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul ((horizontal_direction n₀ _).trans e) (U.sizes _).2 (abs_nonneg _) p.le
  let D := A.station X • A.u-B.station X • B.u
  have eq : A.foot X-B.foot X = A.p-B.p+D := by
    unfold Site.foot Site.atStation D
    abel
  rw [eq,map_add]
  have v := norm_sub_le (Height.h N (A.station X • A.u)) (Height.h N (B.station X • B.u))
  rw [← map_sub] at v
  refine (norm_add_le _ _).trans (add_le_add (h_bound n₀ _) (v.trans ?_))
  rw [mul_add]
  exact add_le_add (c A a) (c B b)

theorem translated_foot (S : Sample R3 χ) (O : R3) (i : Finset S.label) (x : S.label) :
    (S.inUnits O one_pos).Q i x = S.Q i x - O := by
  change ((S.L x).inUnits O 1).foot (Site.moved O 1 (S.X i)) = _
  rw [Site.inUnits_foot,Site.moved,inv_one,one_smul]
  rfl

theorem measure_shift (p : 0 < θ) (O : R3) :
    dist (stretch N θ ((S.inUnits O one_pos).Q i x))
      (stretch N θ ((S.inUnits O one_pos).Q i y)) =
    dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) := by
  rw [translated_foot,translated_foot,translate p]

theorem origin (p : 0 < θ) (O : R3) :
    dist (stretch N θ ((S.inUnits O one_pos).Q i x)) (stretch N θ 0) =
    dist (stretch N θ (S.Q i x)) (stretch N θ O) := by
  rw [translated_foot]
  simpa only [sub_self] using translate (N:=N) p (S.Q i x) O O

end
end Voronoi.Bundle
