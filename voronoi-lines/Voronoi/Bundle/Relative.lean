import Voronoi.Bundle.Directions

/-!
# Reading the two chord lengths in a small cone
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

def width (i j : Site R3) (X : R3) (s : ℝ) :=
  max (dist (i.foot X) (j.foot X)) (‖i.residual (j.foot X)‖/s)

/-- The reference lengths can be upper bounds rather than attained maxima. -/
structure Relative {α : Type} (L : α → Site R3) (τ : ℝ) (I : Finset α)
    (X : R3) (s d W : ℝ) : Prop where
  pos : 0 < s
  angle : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → gap (L x).u (L y).u ∈ Set.Icc (τ*s) s
  real : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist ((L x).foot X) ((L y).foot X) ∈ Set.Icc (τ*d) d
  wide : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → width (L x) (L y) X s ∈ Set.Icc (τ*W) W

theorem residual (i : Site R3) (X Y : R3) :
    Height.h i.u (Y-i.foot X) = i.residual Y := by
  rw [map_sub,offset,Height.horizontal,Site.residual,Site.foot,Site.atStation,
    sub_sub,add_comm]
  rfl

theorem comparison (i j : Site R3) (X : R3) (p : 0 < s) (lo : s ≤ θ) (hi : θ ≤ 8*s)
    (n : ‖N‖ = 1) (v : gap i.u N ≤ θ/2) :
    let D := dist (stretch N θ (i.foot X)) (stretch N θ (j.foot X))
    D ≤ 2*width i j X s ∧ width i j X s ≤ 12*D := by
  have t := p.trans_le lo
  let L := dist (i.foot X) (j.foot X)
  let W := width i j X s
  let D := dist (stretch N θ (i.foot X)) (stretch N θ (j.foot X))
  have a : L ≤ W := le_max_left _ _
  have b : L ≤ D := expanded t _ _
  have l : 0 ≤ L := dist_nonneg
  have e := (i.face_same N).foot
  have r : ‖Height.h (i.face N).u (j.foot X-i.foot X)‖ = ‖i.residual (j.foot X)‖ := by
    conv_lhs => rw [← e X,residual]
    rw [Site.residual,e,Site.residual]
  have low := projection n (i.face N).unit (j.foot X-i.foot X)
  have high := projection (i.face N).unit n (j.foot X-i.foot X)
  rw [r,norm_sub_rev,face_gap i n,norm_sub_rev (j.foot X),← dist_eq_norm] at low
  rw [r,face_gap i n,norm_sub_rev (j.foot X),← dist_eq_norm] at high
  change ‖Height.h N (j.foot X-i.foot X)‖ ≤ _ + gap i.u N * L at low
  change ‖i.residual (j.foot X)‖ ≤ _ + gap i.u N * L at high
  have u := mul_le_mul_of_nonneg_right v l
  have h : ‖i.residual (j.foot X)‖ ≤ s*W := by
    rw [mul_comm,← div_le_iff₀ p]
    exact le_max_right _ _
  have k := perpendicular (N:=N) t (j.foot X) (i.foot X)
  rw [dist_comm] at k
  constructor
  · change D ≤ 2*W
    unfold D
    rw [dist_comm,measured t,max_le_iff,dist_comm (j.foot X),inv_mul_le_iff₀ t]
    refine ⟨by linarith only [a,l],?_⟩
    linarith only [low,u,h,mul_le_mul_of_nonneg_right lo (l.trans a),
      mul_le_mul_of_nonneg_left a t.le,mul_nonneg t.le (l.trans a)]
  change W ≤ 12*D
  rw [show W = width i j X s from rfl,width,max_le_iff,div_le_iff₀ p]
  refine ⟨by linarith only [b,l],?_⟩
  linarith only [high,k,u,mul_le_mul_of_nonneg_left b t.le,
    mul_le_mul_of_nonneg_right hi (l.trans b)]

end
end Voronoi.Bundle
