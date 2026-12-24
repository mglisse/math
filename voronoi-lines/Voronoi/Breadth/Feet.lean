import Voronoi.Breadth.Begin
import Voronoi.Ribbon.Seen

/-!
# An angular witness from bounds on both contacts
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}

open Height Polar

/-- If the two contact distances are small compared with the
transverse motion at one end, its angle gives a polar witness. -/
theorem small_feet (p : Setup c ε η J) (high : 100*c ≤ δ)
    (hit : S.Hit i x y) (m : z ∈ i)
    (n : ‖N‖ = 1) (pos : 0 < ‖normal S i z-N‖) (b : ‖normal S i z-N‖ ≤ c)
    (bar : ‖S.Q i z‖ ≤ c*S.r i*‖normal S i z-N‖)
    (feet : ∀ a, a = x ∨ a = y → ‖S.Q i a‖ ≤ 5*c*S.r i*‖normal S i z-N‖) :
    Witness S N δ i x y ∧
    ‖normal S i z-N‖/10 ≤ β S N i ∧ β S N i ≤ 4*‖normal S i z-N‖ := by
  let t := ‖normal S i z-N‖
  have r := S.positive_r _ hit.mem
  have off : ‖S.X i-S.r i • N‖ ≤ 2*S.r i*t := by
    have e := norm_add_le (S.Q i z) (S.r i • (normal S i z - N))
    rw [norm_smul,Real.norm_of_nonneg r.le,smul_sub,← add_sub_assoc,← center hit.mem] at e
    unfold t
    linarith only [e,bar,mul_le_mul_of_nonneg_right p.cap (mul_pos r pos).le]
  have len : 3*‖S.W N i‖ ≥ S.r i*t := by
    have v := Grouping.horizontal_lower n one_pos (norm_normal hit.mem m)
      (by rw [one_smul]; exact b.trans p.cap)
    rw [one_smul] at v
    have e := norm_sub_le (Height.h N (S.X i)) (Height.h N (S.Q i z))
    rw [← map_sub,← residual hit.mem,map_smul,norm_smul,Real.norm_of_nonneg r.le] at e
    unfold Sample.W t
    linarith only [v,e,h_bound n (S.Q i z),bar,mul_le_mul_of_nonneg_left v r.le,
      mul_le_mul_of_nonneg_right p.tiny (mul_pos r pos).le,mul_pos r pos]
  have cap : ‖S.W N i‖ ≤ 2*S.r i*t := (Grouping.offset_horizontal n _ _).trans off
  have ht : |S.Z N i-S.r i| ≤ S.r i/2 := by
    apply le_trans (Grouping.offset_height n _ _)
    unfold t at off
    linarith only [off,mul_le_mul_of_nonneg_left b r.le,mul_le_mul_of_nonneg_left p.tiny r.le,r]
  have zp : 0 < S.Z N i := by linarith only [(abs_le.mp ht).1,r]
  have l : t/10 ≤ β S N i := by
    rw [Sample.beta,le_div_iff₀ zp]
    linarith only [len,mul_le_mul_of_nonneg_left (abs_le.mp ht).2 (show 0 ≤ t from pos.le),
      show 0 < S.r i*t from mul_pos r pos]
  have u : β S N i ≤ 4*t := by
    rw [Sample.beta,div_le_iff₀ zp]
    linarith only [cap,mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (show 0 ≤ t from pos.le)]
  refine ⟨⟨hit,zp,(show 0 < t/10 from div_pos pos (by norm_num)).trans_le l,
    u.trans (by unfold t; linarith only [b,high,p.pos]),?_⟩,l,u⟩
  intro v hv
  change ‖S.Q i v‖ ≤ δ*‖S.W N i‖
  unfold t at len
  linarith only [feet v hv,mul_le_mul_of_nonneg_left len p.pos.le,
    mul_le_mul_of_nonneg_right high (norm_nonneg (S.W N i)),
    mul_nonneg p.pos.le (norm_nonneg (S.W N i))]

end
end Voronoi.Breadth
