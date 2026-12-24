import Voronoi.Loans.Turn
import Voronoi.Loans.Count

/-!
# A jump forced by the original and the borrowed comparison
-/

namespace Voronoi.Loans

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Strides

/-- The parameter σ is the separation between clusters in a radius
band, after paying for the change of role. The two orientations for
the original tests must agree. The new orientations have no such
restriction here. -/
theorem advance {B₁' B₂' : Frame R3} (f : Strides.Predicts S b t i x e) (g : Strides.Predicts S b t j x e)
    (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : x ∈ j)
    (pos : 0 < t i) (pos' : 0 < t j) (h : 1 ≤ E) (h' : 1 ≤ H)
    (motion : ‖S.Q j x-S.Q i x‖ ≤ 2000 * min (S.d i*E) (S.d j*H))
    (p : 0 < D) (q : D ≤ A) (s : σ ≤ 1/100)
    (budget : 10^19 * (t i*E^2) ≤ σ*D)
    (budget' : 10^19 * (t j*H^2) ≤ σ*A)
    (scale : 10^26 * (t j*H^2) ≤ B)
    (apart : 10^6 * S.r i ≤ S.r j ∨ 10^6 * S.r j ≤ S.r i ∨
      σ*A ≤ min (S.r i) (S.r j)*‖normal S i x-normal S j x‖)
    (use₁ : 10^6 * S.r i ≤ S.r j → Turn S i j x B₁' D)
    (use₂ : 10^6 * S.r j ≤ S.r i → Turn S j i x B₂' A) :
    10^6 * S.r i ≤ S.r j ∧ Turn S i j x B₁' D ∧ 10^5 * D ≤ B := by
  have pi := S.positive_r _ mi
  have pj := S.positive_r _ mj
  have inc := upper f g mi mx mj my pos pos' h h' motion
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^19)] at inc
  have sd := le_trans budget (show σ*D ≤ D/100 by
    linarith only [mul_le_mul_of_nonneg_right s p.le])
  have hs : 0 ≤ σ :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) budget) p
  have sa := mul_le_mul_of_nonneg_left q hs
  have lim := inc.trans_le (max_le (budget.trans sa) budget')
  rcases apart with a|a|a
  · have st := (use₁ a).amount
    rw [min_eq_left (show S.r i ≤ S.r j by linarith only [pi,a])] at inc
    refine ⟨a,use₁ a,?_⟩
    rcases lt_max_iff.mp inc with l|l <;> linarith only [l,sd,scale,st,p]
  · have st := (use₂ a).amount
    rw [norm_sub_rev] at st
    rw [min_eq_right (show S.r j ≤ S.r i by linarith only [pj,a])] at lim
    linarith only [lim,st,mul_le_mul_of_nonneg_right s (p.le.trans q),p,q]
  · exact (lim.not_ge a).elim

end
end Voronoi.Loans
