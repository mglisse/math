import Voronoi.ShortPairs.Pin

/-!
# The transverse separation is stable along successive short chords
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths

namespace Pin

variable (f : Pin S a K O i x y) (g : Pin S a K O j x y)
variable (p : Setup S a t K)
include f g

theorem travel (big : 100*length S i x y ≤ length S j x y) :
    ‖S.Q i y-S.Q j y‖ ≤ 2*length S j x y := by
  have v : ‖S.Q i y-S.Q j y‖ ≤ ‖S.Q i y-S.Q j x‖+length S j x y := by
    unfold length
    rw [norm_sub_rev (S.Q j y) (S.Q j x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith only [v,f.cross g big,g.pos]

theorem sides (big : 100*length S i x y ≤ length S j x y) :
    ‖side S i x y‖ ≤ 2*‖side S j x y‖ ∧ ‖side S j x y‖ ≤ 2*‖side S i x y‖ := by
  have near := f.travel g big
  have a : Bundle.gap (S.L x).u (S.L y).u * dist (S.Q i y) (S.Q j y) ≤
      ‖(S.L x).u-(S.L y).u‖ * (2*length S j x y) :=
    mul_le_mul Bundle.gap_le (by rwa [dist_eq_norm]) dist_nonneg (norm_nonneg _)
  have l := Visits.shift (S.L x) (S.L y) (S.X i) (S.X j)
  have r := Visits.shift (S.L x) (S.L y) (S.X j) (S.X i)
  rw [dist_comm] at r
  change ‖side S i x y‖ ≤ Bundle.gap (S.L x).u (S.L y).u * dist (S.Q i y) (S.Q j y) +
    ‖side S j x y‖ at l
  change ‖side S j x y‖ ≤ Bundle.gap (S.L x).u (S.L y).u * dist (S.Q i y) (S.Q j y) +
    ‖side S i x y‖ at r
  constructor <;> linarith only [g.slow,a,l,r]

include p in
theorem narrow (big : 100*K*length S i x y ≤ length S j x y) :
    10*‖side S j y x‖ ≤ length S j x y := by
  have e : 100*length S i x y ≤ length S j x y := by
    linarith only [big,mul_le_mul_of_nonneg_right p.big f.pos.le]
  have z := f.drift g (by linarith only [e,f.pos])
  have d : dist (S.Q j x) (S.Q i x) ≤ length S j x y := by
    rw [dist_comm,dist_eq_norm]
    linarith only [z,g.pos]
  have t := Visits.shift (S.L y) (S.L x) (S.X j) (S.X i)
  have w : Bundle.gap (S.L y).u (S.L x).u * dist (S.Q j x) (S.Q i x) ≤
      ‖(S.L x).u-(S.L y).u‖ * length S j x y := by
    rw [norm_sub_rev]
    exact mul_le_mul Bundle.gap_le d dist_nonneg (norm_nonneg _)
  have h : ‖side S j y x‖ ≤ ‖(S.L x).u-(S.L y).u‖ * length S j x y + ‖side S i y x‖ :=
    t.trans (add_le_add w le_rfl)
  have k := side_le S i y x
  rw [length_comm] at k
  linarith only [h,e,k,g.slow,side_le S j x y,g.pos]

end Pin

end
end Voronoi.ShortPairs
