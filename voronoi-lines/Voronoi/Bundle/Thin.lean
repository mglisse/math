import Voronoi.Bundle.Frames
import Voronoi.Bundle.Power

/-!
# Comparing views with offsets small even after the stretch
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- The two offsets are at most E, which is small compared with the
angular spread times every diameter under consideration. -/
structure Thin (S : Sample R3 χ) (c θ E : ℝ) (i : Finset S.label) (x y : S.label) : Prop
    extends Visit S c i x y where
  pt : 0 < θ
  capθ : θ ≤ 1
  left : ‖(S.L x).p‖ ≤ E
  right : ‖(S.L y).p‖ ≤ E
  apart : c*θ ≤ ‖(S.L x).u-(S.L y).u‖
  slope : ‖(S.L x).u-(S.L y).u‖ ≤ θ
  short : E ≤ c/10*S.d i
  stretch : E ≤ θ*S.d i

namespace Thin
variable (p : Thin S c θ E i x y) (t : Thin S c θ E j u v)
include p

theorem limit : E ≤ S.d i := p.stretch.trans (mul_le_of_le_one_left p.pd.le p.capθ)
theorem offset_nonneg : 0 ≤ E := (norm_nonneg _).trans p.left

include t
theorem upper (ord : ‖S.X i‖ ≤ ‖S.X j‖) {z : S.label} (hx : z ∈ i) (ox : ‖(S.L z).p‖ ≤ E) :
    (aim S j z)^2 ≤ 150000*(aperture S i+aperture S j)^2 +
      804*(aperture S i+aperture S j)*(θ*‖view S i-view S j‖) := by
  have w : mass S i+mass S j ≤ ‖S.X j‖*(aperture S i+aperture S j)^2 := by
    have e : aperture S i^2+aperture S j^2 ≤ (aperture S i+aperture S j)^2 := by
      linarith only [mul_pos p.ap t.ap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e t.length.le)
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ord (sq_nonneg _))
      rw [sq,← mul_assoc,p.spread,mass]
    · rw [sq,← mul_assoc,t.spread,mass]
  have z₀ : S.d i ≤ ‖S.X j‖*(aperture S i+aperture S j) := by
    linarith only [p.spread,mul_le_mul_of_nonneg_right ord p.ap.le,mul_pos t.length t.ap]
  have a := cost p.toPose t.toPose hx t.hit.left (ox.trans t.limit) (t.left.trans p.limit) ox t.left
  apply le_of_mul_le_mul_left _ t.length
  have b := p.stretch.trans (mul_le_mul_of_nonneg_left z₀ p.pt.le)
  linarith only [a,w,p.ma,t.ma,
    mul_le_mul_of_nonneg_right b (norm_nonneg (view S i-view S j)),
    mul_nonneg p.offset_nonneg (norm_nonneg (view S i-view S j))]

theorem angle (ord : ‖S.X i‖ ≤ ‖S.X j‖) (cap : ‖view S i-view S j‖ ≤ 1) :
    θ*‖view S i-view S j‖ ≤ cone (16/c)*(aperture S i+aperture S j) := by
  let R := max (aim S j x) (aim S j y)
  let a := aperture S i+aperture S j
  have pa : 0 < a := add_pos p.ap t.ap
  have pos := div_pos (by norm_num : (0:ℝ) < 16) p.pc
  have ub : θ*‖view S i-view S j‖ ≤ 16/c*(2*R+402*a) := by
    refine (axes (S.L x).unit (S.L y).unit p.pc p.pt p.apart (p.slope.trans p.capθ)
      p.unit t.unit cap).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    change aim S i x+aim S i y+aim S j x+aim S j y ≤ _
    unfold R a
    linarith only [p.projection p.hit.left,p.projection p.hit.right,t.ap,
      le_max_left (aim S j x) (aim S j y),le_max_right (aim S j x) (aim S j y)]
  have l : R^2 ≤ 150000*a^2 + 804*a*(θ*‖view S i-view S j‖) := by
    rcases max_choice (aim S j x) (aim S j y) with l|l
    · exact (congrArg (fun t => t^2) l).le.trans (p.upper t ord p.hit.left p.left)
    · exact (congrArg (fun t => t^2) l).le.trans (p.upper t ord p.hit.right p.right)
  have g : R ≤ coef (16/c)*a := solve pos pa
    (l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ub (by positivity))))
  change _ ≤ cone (16/c)*a
  unfold cone
  linarith only [ub,mul_le_mul_of_nonneg_left g pos.le]

theorem distance (cap : ‖view S i-view S j‖ ≤ 1) :
    θ*‖view S i-view S j‖ ≤ cone (16/c)*(aperture S i+aperture S j) := by
  rcases le_total ‖S.X i‖ ‖S.X j‖ with a|a
  · exact p.angle t a cap
  rw [norm_sub_rev,add_comm]
  exact t.angle p a (by rwa [norm_sub_rev])

end Thin

end
end Voronoi.Bundle
