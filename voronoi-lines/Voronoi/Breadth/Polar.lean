import Voronoi.Breadth.Begin
import Voronoi.Ribbon.Seen

/-!
# An angular witness measured from a nearby contact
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

structure Pin (S : Sample R3 χ) (ε s D : ℝ) (i : Finset S.label) (x y z : S.label) : Prop where
  hit : S.Hit i x y
  first : z = x ∨ z = y
  near : ‖S.Q i z‖ ≤ s
  off : ∀ a, a = x ∨ a = y → ‖(S.L a).p‖ ≤ s
  small : s ≤ ε*D

namespace Pin
variable (h : Pin S ε s D i x y z)
include h

theorem mem : z ∈ i := h.hit.mem_of h.first

theorem foot (p : Aligned S c) (bar : s ≤ c*S.r i*‖normal S i z-N‖)
    (low : ∀ a, a = x ∨ a = y → |inner ℝ (S.L a).u N| ≤ c*‖normal S i z-N‖)
    (m : u = x ∨ u = y) :
    ‖S.Q i u‖ ≤ 5*c*S.r i*‖normal S i z-N‖ := by
  let R := ‖normal S i z-N‖
  have b : |inner ℝ (S.L u).u (normal S i z)| ≤ 3*c*R := by
    have d := (abs_real_inner_le_norm ((S.L u).u-(S.L z).u) (normal S i z-N)).trans
      (mul_le_mul_of_nonneg_right (p i h.hit.mem _ (h.hit.mem_of m) _ h.hit.mem z h.mem)
        (norm_nonneg _))
    rw [inner_sub_left,inner_sub_right,inner_sub_right,normal_orth] at d
    unfold R
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,
      (abs_le.mp (low u m)).1,(abs_le.mp (low u m)).2,
      (abs_le.mp (low z h.first)).1,(abs_le.mp (low z h.first)).2]
  have t := abs_real_inner_le_norm (S.L u).u (S.Q i z)
  rw [(S.L u).unit,one_mul] at t
  have a : |(S.L u).station (S.X i)| ≤ s + S.r i*(3*c*R) := by
    rw [Site.station,center h.hit.mem z,inner_add_right,real_inner_smul_right]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (S.positive_r _ h.hit.mem)]
    exact add_le_add (t.trans h.near) (mul_le_mul_of_nonneg_left b (S.positive_r _ h.hit.mem).le)
  have f := norm_add_le (S.L u).p ((S.L u).station (S.X i) • (S.L u).u)
  rw [norm_smul,Real.norm_eq_abs,(S.L u).unit,mul_one] at f
  apply le_trans f
  unfold R at a
  linarith only [a,h.off u m,bar]

open Height Polar

theorem polar (p : Setup c ε η J) (dir : Aligned S c) (high : 100*c ≤ δ)
    (n : ‖N‖ = 1) (pos : 0 < ‖normal S i z-N‖) (b : ‖normal S i z-N‖ ≤ c)
    (bar : s ≤ c*S.r i*‖normal S i z-N‖)
    (low : ∀ a, a = x ∨ a = y → |inner ℝ (S.L a).u N| ≤ c*‖normal S i z-N‖) :
    Witness S N δ i x y ∧
    ‖normal S i z-N‖/10 ≤ β S N i ∧ β S N i ≤ 4*‖normal S i z-N‖ := by
  let t := ‖normal S i z-N‖
  have r := S.positive_r _ h.hit.mem
  have off : ‖S.X i-S.r i • N‖ ≤ 2*S.r i*t := by
    have e := norm_add_le (S.Q i z) (S.r i • (normal S i z - N))
    rw [norm_smul,Real.norm_of_nonneg r.le,smul_sub,← add_sub_assoc,← center h.hit.mem] at e
    unfold t
    linarith only [e,h.near,bar,mul_le_mul_of_nonneg_right p.cap (mul_pos r pos).le]
  have len : 3*‖S.W N i‖ ≥ S.r i*t := by
    have v := Grouping.horizontal_lower n one_pos (norm_normal h.hit.mem h.mem)
      (by rw [one_smul]; exact b.trans p.cap)
    rw [one_smul] at v
    have e := norm_sub_le (Height.h N (S.X i)) (Height.h N (S.Q i z))
    rw [← map_sub,← residual h.hit.mem,map_smul,norm_smul,Real.norm_of_nonneg r.le] at e
    unfold Sample.W t
    linarith only [v,e,h_bound n (S.Q i z),h.near,bar,mul_le_mul_of_nonneg_left v r.le,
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
  refine ⟨⟨h.hit,zp,(show 0 < t/10 from div_pos pos (by norm_num)).trans_le l,
    u.trans (by unfold t; linarith only [b,high,p.pos]),?_⟩,l,u⟩
  intro v hv
  change ‖S.Q i v‖ ≤ δ*‖S.W N i‖
  unfold t at len
  linarith only [h.foot dir bar low hv,mul_le_mul_of_nonneg_left len p.pos.le,
    mul_le_mul_of_nonneg_right high (norm_nonneg (S.W N i)),
    mul_nonneg p.pos.le (norm_nonneg (S.W N i))]

end Pin

end
end Voronoi.Breadth
