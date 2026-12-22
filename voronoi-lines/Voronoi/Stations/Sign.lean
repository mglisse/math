import Voronoi.Stations.Costs

/-!
# The sign predicted by the larger mark
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

theorem Costs.price (a : Costs D r R M d) (pr : 0 < r) (pR : 0 < R)
    (low : -(D^2) ≤ 100000*r*α) (high : R*β ≤ 3*D^2) :
    -(M*d) ≤ 10*(α-β) := by
  have l : -(M*d) ≤ 1000*α := by
    apply le_of_mul_le_mul_left _ pr
    linarith only [a.first,low,sq_nonneg D]
  have h : 1000*β ≤ M*d := by
    apply le_of_mul_le_mul_left _ pR
    linarith only [a.last,high,sq_nonneg D]
  linarith only [l,h,nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a.first)
    (mul_pos (by norm_num) pr)]

theorem Costs.shallow (a : Costs D r R M d) (pr : 0 < r) (n : 0 ≤ M)
    (tiny : d ≤ 1/1000000)
    (low : -(D^2) ≤ 100000*r*α) (high : r*α ≤ 2*D^2) : 1000*|α| ≤ M := by
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 1000),abs_le]
  have p := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tiny n) pr.le
  constructor <;> apply le_of_mul_le_mul_left _ pr <;>
    linarith only [p,low,high,a.first,mul_nonneg pr.le n]

theorem same_sign (f : Along b X) (g : Along b W)
    (d : 0 < ‖W‖*‖X‖) (low : -(‖W‖*‖X‖) ≤ 10*inner ℝ X W) :
    0 < inner ℝ X b.e * inner ℝ W b.e := by
  by_contra! h
  have p := mul_le_mul f.signed g.signed (by positivity) (by positivity)
  have w := f.product W
  rw [mul_mul_mul_comm (100:ℝ),← abs_mul,abs_of_nonpos h] at p
  linarith only [p,w,le_abs_self (inner ℝ X W-inner ℝ X b.e * inner ℝ W b.e),low,d]

/-- Orient the third coordinate once. -/
def sense (b : Frame R3) (W : R3) := decide (0 ≤ inner ℝ W b.e)

theorem axes_caps (h : Caps S b) (e : Bool) : Caps S (Angular.axes b e) := by
  cases e
  · exact h.flip
  exact h

theorem predict (f : Along b X) (g : Along b W) (d : 0 < ‖W‖*‖X‖)
    (low : -(‖W‖*‖X‖) ≤ 10*inner ℝ X W) :
    99*‖X‖ ≤ 100*inner ℝ X (Angular.axes b (sense b W)).e := by
  have l := same_sign f g d low
  have a := f.signed
  by_cases h : 0 ≤ inner ℝ W b.e
  · rw [abs_of_pos (pos_of_mul_pos_left l h)] at a
    simpa only [sense,h,decide_true,Angular.axes,if_true] using a
  have n : inner ℝ X b.e ≤ 0 := by
    by_contra! deny
    exact l.not_ge (mul_nonpos_of_nonneg_of_nonpos deny.le (lt_of_not_ge h).le)
  rw [abs_of_nonpos n] at a
  simp only [sense,h,decide_false,Angular.axes,Bool.false_eq_true,if_false,Frame.flip,inner_neg_right]
  exact a

end
end Voronoi.Stations
