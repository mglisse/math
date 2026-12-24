import Voronoi.Returns.Turn

/-!
# A point on one line far from the other line
-/

namespace Voronoi.Returns

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

theorem closest (L : Site R3) (Q X : R3) : ‖L.residual Q‖ ≤ ‖Q-L.foot X‖ := by
  rw [← Bundle.residual L X]
  exact Height.h_bound L.unit _

theorem Cut.point (b : Cut S a i z I) (mi : i ∈ S.M) (mx : x ∈ I) (my : y ∈ i \ I) :
    ∃ Q, (a i*S.d i)/3 ≤ ‖(S.L y).residual ((S.L x).foot Q)‖ ∧
        ‖(S.L x).foot Q-S.Q i y‖ ≤ 2*S.d i := by
  let Q := S.Q i z
  let P := (S.L x).foot Q
  have g : ‖Q-P‖ ≤ S.d i := (closest (S.L x) Q (S.X i)).trans
    (Aspect.span mi (b.sub mx) (b.sub b.mem))
  refine ⟨Q,?_,?_⟩
  · have l := (closest (S.L y) Q P).trans
      (norm_sub_le_norm_sub_add_norm_sub Q P ((S.L y).foot P))
    change ‖(S.L y).residual Q‖ ≤ ‖(S.L x).residual Q‖+‖(S.L y).residual P‖ at l
    exact le_of_add_le_add_left ((b.split _ mx _ my).trans l)
  have f := norm_sub_le_norm_sub_add_norm_sub P Q (S.Q i y)
  rw [norm_sub_rev P Q] at f
  linarith only [f,g,Aspect.span mi (mem_sdiff.mp my).1 (b.sub b.mem)]

theorem square_diff (X Y Z : R3) :
    |‖X-Y‖^2-‖X-Z‖^2| ≤ ‖Y-Z‖*(‖X-Y‖+‖X-Z‖) := by
  have e := abs_norm_sub_norm_le (X-Y) (X-Z)
  rw [sub_sub_sub_cancel_left,norm_sub_rev Z Y] at e
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖X-Y‖+‖X-Z‖),mul_comm]
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem projection (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) (Q : R3) :
    2*S.r i*|inner ℝ ((S.L y).residual ((S.L x).foot Q)) (normal S i y)| ≤
      ‖S.Q i y-S.Q i x‖ * (2*‖(S.L x).foot Q-S.Q i y‖+‖S.Q i y-S.Q i x‖) := by
  let P := (S.L x).foot Q
  rw [real_inner_comm,Stations.residual_dot S i y i,
    ← abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) (S.positive_r _ mi)),← abs_mul,
    Aspect.loss mi my mx]
  exact (square_diff P (S.Q i y) (S.Q i x)).trans
    (mul_le_mul_of_nonneg_left (by
      linarith only [norm_sub_le_norm_sub_add_norm_sub P (S.Q i y) (S.Q i x)]) (norm_nonneg _))

end
end Voronoi.Returns
