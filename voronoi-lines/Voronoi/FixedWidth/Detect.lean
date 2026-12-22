import Voronoi.FixedWidth.Probe

/-!
# The transverse component determines the sign of a sufficiently large turn
-/

namespace Voronoi.FixedWidth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {e a : ℝ} {M₀ N₀ U₀ Z₀ F₀ V₀ : R3}

theorem signed (axis : ‖U‖ = 1) (m : ‖M₀‖ = 1) (n : ‖N₀‖ = 1)
    (tiny : ‖M₀-N₀‖ ≤ 1/100)
    (flat : inner ℝ U M₀ = 0) (across : inner ℝ U W = 0)
    (wide : H ≤ 4*‖W‖) (p : 0 < H*‖M₀-N₀‖) (h : 0 < H)
    (low : 1000000*|inner ℝ U (M₀-N₀)| ≤ 6*‖M₀-N₀‖)
    (tip : 1000000*|inner ℝ M₀ W| ≤ H*‖M₀-N₀‖)
    (price : -(30*(H*‖M₀-N₀‖)) ≤ 1000000 * inner ℝ (M₀-N₀) W) :
    ‖M₀-N₀‖ ≤ 4*inner ℝ (Frame.direction W) (M₀-N₀) := by
  have w : 0 < ‖W‖ := by linarith only [wide,h]
  have d : 0 < ‖M₀-N₀‖ := pos_of_mul_pos_right p h.le
  let V := Frame.direction W
  have orth : |inner ℝ U V| ≤ 1-100*(1/100) := by
    apply le_of_mul_le_mul_right _ w
    unfold V
    rw [coord w,across,abs_zero]
    norm_num
  have tilt : |inner ℝ V M₀| ≤ 4*(1/100) := by
    apply le_of_mul_le_mul_right _ w
    unfold V
    rw [real_inner_comm M₀,coord w]
    linarith only [tip,mul_le_mul_of_nonneg_left tiny h.le,wide,w]
  have abs := detect axis (Frame.dir_unit w) m n orth flat tilt (by norm_num) tiny
    (by linarith only [low,d])
  rcases le_total 0 (inner ℝ (Frame.direction W) (M₀-N₀)) with v|v
  · rw [abs_of_nonneg v] at abs
    linarith only [abs,d]
  rw [abs_of_nonpos v] at abs
  have r := mul_le_mul_of_nonneg_right abs w.le
  rw [real_inner_comm (M₀-N₀),neg_mul,mul_comm (inner ℝ (M₀-N₀) (Frame.direction W)),
    ← real_inner_smul_right,← Frame.dir_eq w] at r
  linarith only [r,price,p,mul_le_mul_of_nonneg_right wide d.le]

def look (S : Sample R3 χ) (i) (x) (P : R3) := Frame.direction (Height.h (S.L x).u (P-S.Q i x))

theorem Probe.unit (p : Probe S i x H V) (pos : 0 < H) : ‖look S i x V‖ = 1 :=
  Frame.dir_unit (by linarith only [p.across,pos])
namespace Match
variable (h : Match S i j x y H e)
include h

theorem low :
    1000000*|inner ℝ (S.L x).u (normal S i x-normal S j y)| ≤
      6*‖normal S i x-normal S j y‖ := by
  rw [inner_sub_right,normal_orth,zero_sub,abs_neg]
  apply le_of_mul_le_mul_left _ h.pos
  have d : 1000000*H ≤ e := by linarith only [h.le,h.short]
  linarith only [h.axis h.left,
    mul_le_mul_of_nonneg_right d (abs_nonneg (inner ℝ (S.L x).u (normal S j y)))]

theorem sign (p : Probe S i x H V) (cap : ‖normal S i x-normal S j y‖ ≤ 1/100) :
    ‖normal S i x-normal S j y‖ ≤ 4 * inner ℝ (look S i x V) (normal S i x-normal S j y) := by
  obtain ⟨u,a,v,b,rfl⟩ := p.point
  let F := (S.L u).foot (S.Q i v)-S.Q i x
  let U := (S.L x).u
  let M := normal S i x
  let N := normal S j y
  have l : 1000000*|inner ℝ M F| ≤ H*‖M-N‖ := h.toLarge.loss_bound a b
  refine signed (S.L x).unit (norm_normal h.first h.left) (norm_normal h.second h.right)
    cap (normal_orth ..) (Height.right (S.L x).unit _) p.across h.toLarge.budget h.pos h.low ?_ ?_
  · rw [Height.horizontal,inner_sub_right,real_inner_smul_right,
      real_inner_comm (S.L x).u,normal_orth,mul_zero,sub_zero]
    exact l
  have t := (Height.z_bound (S.L x).unit F).trans (loss h.first h.left a b).1
  have z : 1000000 * |Height.z U F| ≤ 2*e := by linarith only [t,h.short]
  have proj : 1000000*(Height.z U F * inner ℝ (M-N) U) ≤ 12*(H*‖M-N‖) := by
    rw [real_inner_comm U]
    have w : inner ℝ U (M-N) = -inner ℝ U N := by
      rw [inner_sub_right,show inner ℝ U M = 0 from normal_orth ..,zero_sub]
    rw [w]
    have f := le_abs_self (Height.z U F * -inner ℝ U N)
    rw [abs_mul,abs_neg] at f
    have d : e*|inner ℝ U N| ≤ 6*(H*‖M-N‖) := h.axis h.left
    linarith only [f,d,mul_le_mul_of_nonneg_right z (abs_nonneg (inner ℝ U N))]
  change -(30*(H*‖M-N‖)) ≤ 1000000*inner ℝ (M-N) (Height.h U F)
  rw [Height.horizontal,inner_sub_right,real_inner_smul_right,inner_sub_left _ _ F]
  have g : 1000000 * inner ℝ N F ≤ 11 * (H*‖M-N‖) := h.projected a b
  have pos : 0 < H*‖M-N‖ := h.toLarge.budget
  linarith only [proj,l,neg_le_abs (inner ℝ M F),g,pos]

end Match

end
end Voronoi.FixedWidth
