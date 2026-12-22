import Voronoi.Chords.Shared

/-!
# Offsets relative to a line, keeping the original viewing direction
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

/-- Project the reference point of line x to line z. Subtract the
reference point to get an offset perpendicular to z. -/
def leg (S : Sample R3) (x z : S.label) :=
  (S.L z).foot (S.L x).p - (S.L x).p

def arm (S : Sample R3) (x z : S.label) := ‖leg S x z‖
def ray (S : Sample R3) (x z : S.label) := Frame.direction (leg S x z)

theorem leg_orth (S : Sample R3) (x z : S.label) :
    inner ℝ (S.L z).u (leg S x z) = 0 := by
  rw [leg,← neg_sub,inner_neg_right]
  exact neg_eq_zero.mpr ((S.L z).residual_orth _)

theorem leg_near (S : Sample R3) (x z : S.label) :
    |arm S x z-width S x z| ≤ slope S x z*‖(S.L x).p‖ := by
  have t := abs_norm_sub_norm_le (leg S x z) (-spanVec S x z)
  rw [norm_neg] at t
  refine t.trans ?_
  have e : leg S x z - -spanVec S x z =
      ((S.L z).station (S.L x).p) • (S.L z).u := by
    unfold leg Site.foot Site.atStation spanVec
    abel
  rw [e,norm_smul,Real.norm_eq_abs,(S.L z).unit,mul_one]
  have w := abs_real_inner_le_norm ((S.L z).u-(S.L x).u) (S.L x).p
  rw [inner_sub_left,Site.direction_orth,sub_zero] at w
  exact w

theorem leg_pos (d : x ≠ z) : 0 < arm S x z := by
  apply norm_sub_pos_iff.mpr
  simpa only [Site.atStation,zero_smul,add_zero] using
    S.skew.disjoint z x d.symm ((S.L z).station (S.L x).p) 0

theorem ray_unit (S : Sample R3) {x z : S.label} (d : x ≠ z) : ‖ray S x z‖ = 1 :=
  Frame.dir_unit (leg_pos d)

theorem ray_dot (S : Sample R3) {x z : S.label} (d : x ≠ z) (W : R3) :
    arm S x z * inner ℝ (ray S x z) W = inner ℝ (leg S x z) W := by
  rw [← real_inner_smul_left]
  exact congrArg (fun z => inner ℝ z W) (Frame.dir_eq (leg_pos d)).symm

theorem ray_orth (S : Sample R3) {x z : S.label} (d : x ≠ z) :
    inner ℝ (S.L z).u (ray S x z) = 0 := by
  apply (mul_eq_zero.mp (show arm S x z * inner ℝ (S.L z).u (ray S x z) = 0 from ?_)).resolve_left
    (leg_pos d).ne'
  rw [real_inner_comm,ray_dot _ d,real_inner_comm,leg_orth]

theorem ray_perp (S : Sample R3) {x z : S.label} (d : x ≠ z) :
    |inner ℝ (S.L x).u (ray S x z)| ≤ slope S x z := by
  have r := abs_real_inner_le_norm ((S.L z).u-(S.L x).u) (ray S x z)
  rwa [inner_sub_left,ray_orth _ d,zero_sub,abs_neg,ray_unit _ d,mul_one] at r

theorem offset_arm (S : Sample R3) (x z : S.label) : ‖(S.L z).p‖ ≤ arm S x z + ‖(S.L x).p‖ := by
  have t := norm_add_le (leg S x z) (S.L x).p
  rw [show leg S x z + (S.L x).p = (S.L z).foot (S.L x).p from sub_add_cancel _ _] at t
  exact ((S.L z).sizes _).1.trans t

theorem arm_fits (S : Sample R3) (x z : S.label) :
    arm S x z ≤ ‖(S.L z).p‖ + 2*‖(S.L x).p‖ := by
  have e := norm_sub_le ((S.L z).foot (S.L x).p) (S.L x).p
  have g := norm_add_le (S.L z).p (((S.L z).station (S.L x).p) • (S.L z).u)
  rw [norm_smul,Real.norm_eq_abs,(S.L z).unit,mul_one] at g
  have t := abs_real_inner_le_norm (S.L z).u (S.L x).p
  rw [(S.L z).unit,one_mul] at t
  unfold arm leg Site.foot Site.atStation at *
  unfold Site.station at *
  linarith only [e,g,t]

end
end Voronoi.Chords
