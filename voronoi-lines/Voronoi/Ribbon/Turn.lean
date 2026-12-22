import Voronoi.Ribbon.Costs

/-!
# The turn is small when two pairs match across the bundle
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Patch (S : Sample R3 χ) (c M θ h : ℝ) : Prop where
  pc : 0 < c
  cap : c ≤ 1
  ph : 0 < h
  slope : 2*θ ≤ c
  big : 1 ≤ M
  side : ∀ i ∈ S.M, 100*M*θ*S.d i ≤ h
  small : ∀ i ∈ S.M, 100*h ≤ S.d i
  off : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).p‖ ≤ h
  turn : ∀ ⦃i x y⦄, S.Hit i x y → ‖(S.L y).u-(S.L x).u‖ ≤ θ

namespace Patch
variable (w₀ : Patch S c M θ h)
include w₀

theorem transverse (a : S.Hit i x y) (gap : c*h ≤ ‖(S.L x).p-(S.L y).p‖) :
    2*|inner ℝ (S.L x).u ((S.L x).p-(S.L y).p)| ≤ ‖(S.L x).p-(S.L y).p‖ := by
  have s := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (S.L y).p
  have r := mul_le_mul (w₀.turn a) (w₀.off _ a.mem _ a.right)
    (norm_nonneg _) ((norm_nonneg _).trans (w₀.turn a))
  rw [inner_sub_left,Site.direction_orth] at s
  rw [inner_sub_right,Site.direction_orth]
  linarith only [s,r,gap,mul_le_mul_of_nonneg_right w₀.slope w₀.ph.le]

theorem upper (a : S.Hit i x y) (p : Bill S h B i x) (q : Bill S h B i y)
    (t : Bill S h C j u) (r : Bill S h C j v) (gap : c*h ≤ ‖(S.L x).p-(S.L y).p‖)
    (l : close S c h x u) (k : close S c h y v) (cap : ‖view S i-view S j‖ ≤ 1) :
    h*‖view S i-view S j‖ ≤ turnCost c*(B+C) := by
  have g := bearing (mul_pos w₀.pc w₀.ph) (S.L x).unit gap (w₀.transverse a gap)
    p.unit t.unit cap
  change _ ≤ 8*(c*h*(aim S i x + aim S j x)+_+_) at g
  have left := p.offset q
  have right : |inner ℝ ((S.L x).p-(S.L y).p) (view S j)| ≤
      B+(B+C)+c*h/64*‖view S i-view S j‖ := by
    have d := p.relative r k
    have e := q.relative t l
    rw [← neg_sub,inner_neg_left,inner_sub_right] at d
    rw [inner_sub_right] at e
    apply abs_le.mpr
    constructor <;> linarith only [d,e,(abs_le.mp left).1,(abs_le.mp left).2]
  have z : c*h*aim S j x ≤ 100*(B+C)+c*h/64*‖view S i-view S j‖ := by
    have b := t.product (aim S j x)
    have d := p.drift_bound t
    linarith only [mul_le_mul_of_nonneg_left (le_trans b (add_le_add_left d (16384*C))) w₀.pc.le,
      mul_le_mul_of_nonneg_right w₀.cap (add_nonneg p.pos t.pos),mul_nonneg w₀.pc.le p.pos,
      p.pos,t.pos]
  have e := (mul_le_mul_of_nonneg_left p.aim_bound w₀.pc.le).trans (mul_le_of_le_one_left p.pos w₀.cap)
  unfold turnCost
  rw [div_mul_eq_mul_div,le_div_iff₀ w₀.pc]
  linarith only [g,left,right,z,e,p.pos,t.pos]

end Patch

end
end Voronoi.Ribbon

