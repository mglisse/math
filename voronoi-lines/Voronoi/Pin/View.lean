import Voronoi.Pin.Cone

/-!
# Two nearby contacts control the change of view measured in stretched coordinates
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Sight (θ R : ℝ) (S : Sample R3 χ) (i j : Finset S.label) (u : S.label) : Prop where
  left : Pose S i
  right : j ∈ S.M
  length : 0 < ‖S.X j‖
  mem : u ∈ j
  cap : ‖view S i-view S j‖ ≤ 1
  order : ‖S.X i‖ ≤ ‖S.X j‖
  off : ‖(S.L u).p‖ ≤ θ*R*‖S.X i‖
  small : ‖S.Q j u‖ ≤ R*‖S.X j‖
  pos : 0 < R

def cost (τ : ℝ) := 1 + Nearby.multiple 1 (16/τ) + 2*Nearby.reach 1 (16/τ)

theorem cost_pos (p : 0 < τ) : 0 < cost τ := by
  unfold cost Nearby.reach Nearby.multiple
  positivity

namespace Sight
variable (h : Sight θ R S i j u) (p : Cone τ θ N S)
include h p

theorem power (hx : x ∈ i) (small : ‖S.Q i x‖ ≤ R*‖S.X i‖)
    (tiny : ‖(S.L x).p‖ ≤ θ*R*‖S.X i‖) :
    (aim S j x)^2 ≤ (1+1)^2 * R^2 + 4*1*R*(θ*‖view S i-view S j‖) := by
  have t := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h.pos.le p.cap) h.left.length.le
  have a := Nearby.one_side h.left.mem h.left.length hx small (h.off.trans t)
  have b := Nearby.one_side h.right h.length h.mem h.small
    ((tiny.trans t).trans (mul_le_mul_of_nonneg_left h.order h.pos.le))
  have z := drift _ _ (view S i) (view S j) tiny h.off
  rw [← neg_sub,inner_neg_left] at a
  apply le_of_mul_le_mul_left _ h.length
  linarith only [a,b,z,mul_nonneg h.left.length.le (sq_nonneg (aim S i u)),
    mul_le_mul_of_nonneg_left h.order (sq_nonneg R),
    mul_le_mul_of_nonneg_left h.order
      (mul_nonneg (mul_pos p.pt h.pos).le (norm_nonneg (view S i-view S j)))]

theorem angle (a : S.Hit i x y) (pt : 0 < τ)
    (sx : ‖S.Q i x‖ ≤ R*‖S.X i‖ ∧ ‖(S.L x).p‖ ≤ θ*R*‖S.X i‖)
    (sy : ‖S.Q i y‖ ≤ R*‖S.X i‖ ∧ ‖(S.L y).p‖ ≤ θ*R*‖S.X i‖) :
    aim S i x + aim S j x + 2*θ*‖view S i-view S j‖ ≤ cost τ*R := by
  have proj (z) (s : ‖S.Q i z‖ ≤ R*‖S.X i‖) : aim S i z ≤ R := by
    apply le_of_mul_le_mul_left _ h.left.length
    rw [h.left.station,mul_comm _ R]
    exact ((S.L z).sizes _).2.trans s
  have ha : 0 < 16/τ := by positivity
  let Z := max (aim S j x) (aim S j y)
  have ub : θ*‖view S i-view S j‖ ≤ (16/τ)*(2*R+2*Z) := by
    refine (axes (S.L x).unit (S.L y).unit pt p.pt (p.angle a) ((p.turn a).trans p.cap)
      h.left.unit (Frame.dir_unit h.length) h.cap).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
    change aim S i x+aim S i y+aim S j x+aim S j y ≤ _
    unfold Z
    linarith only [proj _ sx.1,proj _ sy.1,
      le_max_left (aim S j x) (aim S j y),le_max_right (aim S j x) (aim S j y)]
  have t : Z^2 ≤ (1+1)^2 * R^2 + 4*1*R*(θ*‖view S i-view S j‖) := by
    rcases max_choice (aim S j x) (aim S j y) with e|e
    · exact (congrArg (fun t => t^2) e).le.trans (h.power p a.left sx.1 sx.2)
    · exact (congrArg (fun t => t^2) e).le.trans (h.power p a.right sy.1 sy.2)
  have pos := h.pos
  have g : Z ≤ Nearby.multiple 1 (16/τ)*R := Nearby.limit_size one_pos ha pos
    (t.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ub (by positivity))))
  have f : aim S j x ≤ Z := le_max_left _ _
  unfold cost Nearby.reach
  linarith only [ub,mul_le_mul_of_nonneg_left g ha.le,g,f,proj _ sx.1]

end Sight

end
end Voronoi.Pin
