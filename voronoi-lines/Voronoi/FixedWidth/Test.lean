import Voronoi.FixedWidth.Setup

/-!
# Testing a winning line on either side of a projected contact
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

namespace Large
variable (h : Large S i j x y H e)
include h

theorem shifted (a : u ∈ i) {t : ℝ} (et : |t| = e) :
    t*inner ℝ (S.L u).u (normal S j y) ≤ inner ℝ (normal S j y) (S.Q j y-S.Q i x) +
      5*(H*‖normal S i x-normal S j y‖) := by
  let P := (S.L u).foot (S.Q i x)
  let V := (S.L u).u
  let B := H*‖normal S i x-normal S j y‖
  let M := normal S i x
  let N := normal S j y
  let F := P-S.Q i x
  have b : ‖F‖ ≤ 2*H := by
    rw [show F = P-S.Q i x from rfl,norm_sub_rev]
    exact h.width _ a _ h.left
  have l : inner ℝ N F ≥ -3*B := by
    have q := (real_inner_le_norm (M-N) F).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
    rw [inner_sub_left] at q
    have f : 1000000*|inner ℝ M F| ≤ B := h.loss_bound a h.left
    have p : 0 < B := h.budget
    unfold B at f p ⊢
    change 1000000*|inner ℝ M F| ≤ H*‖M-N‖ at f
    change 0 < H*‖M-N‖ at p
    change _ ≥ -3*(H*‖M-N‖)
    linarith only [f,q,p,neg_le_abs (inner ℝ M F)]
  have g : ‖P+t • V-S.Q j y‖ ≤ 2*e := by
    have f := norm_add_le (P-S.Q j y) (t • V)
    rw [sub_add_eq_add_sub,norm_smul,Real.norm_eq_abs,et,
      show ‖V‖ = 1 from (S.L u).unit,mul_one] at f
    have g := h.small
    rw [norm_sub_rev] at g
    linarith only [f,norm_sub_le_norm_sub_add_norm_sub P (S.Q i x) (S.Q j y),
      (loss h.first h.left a h.left).1,g,h.short,h.pe]
  have z : 2*S.r j*inner ℝ N (P+t • V-S.Q j y) ≤ ‖P+t • V-S.Q j y‖^2 := by
    have f := Aspect.test h.second h.right u ((S.L u).station (S.Q i x)+t)
    rw [Site.atStation,add_smul,← add_assoc] at f
    exact f
  have r : inner ℝ N (P+t • V-S.Q j y) ≤ 2*B := by
    apply le_of_mul_le_mul_left _ (S.positive_r _ h.second)
    have cost : e^2 ≤ S.r j*B := h.cost'
    linarith only [z,pow_le_pow_left₀ (norm_nonneg _) g 2,cost]
  rw [show P+t • V-S.Q j y = F+t • V-(S.Q j y-S.Q i x) by unfold F; abel,
      inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_comm V] at r
  change t*inner ℝ V N ≤ inner ℝ N _+5*B
  linarith only [l,r]

theorem test (a : u ∈ i) :
    e*|inner ℝ (S.L u).u (normal S j y)| ≤ inner ℝ (normal S j y) (S.Q j y-S.Q i x) +
      5*(H*‖normal S i x-normal S j y‖) := by
  rcases le_total 0 (inner ℝ (S.L u).u (normal S j y)) with l|l
  · rw [abs_of_nonneg l]
    exact h.shifted a (abs_of_pos h.pe)
  rw [abs_of_nonpos l,mul_neg,← neg_mul]
  exact h.shifted a ((abs_neg _).trans (abs_of_pos h.pe))

end Large

end
end Voronoi.FixedWidth
