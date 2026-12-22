import Voronoi.ContactOrder.Patch

/-!
# The two sets of contact data at a common core center
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}
open Local

namespace Patch
variable (u : Patch P H L η B δ)
include u

theorem compare (m : e ∈ H) (n : w ∈ H) (a) :
    ‖S.grad B (P.base w) (site w a)-S.grad B (P.base e) (site e a)‖ ≤ 26*δ :=
  dual_estimate (u.core _ m).mem ((u.core _ m).inc a) (u.start m).1
    (u.core _ n).mem ((u.core _ n).inc a) (u.start n).1
    (by linarith only [u.cap]) (u.contacts a _ m _ n) (u.vertical _ m a) (u.vertical _ n a)

theorem at_center (m : e ∈ H) (n : w ∈ H) (a) :
    ‖S.grad B (P.base e) (site w a)-S.grad B (P.base e) (site e a)‖ ≤ 1000*δ := by
  have t := gradient_change (S.Y B (P.base w)) (S.Y B (P.base e)-S.Y B (P.base w)) (u.direction n a)
  rw [add_sub_cancel] at t
  have d := (u.centers _ n _ m).trans (u.core_size m)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (S.grad B (P.base w) (site w a)) _).trans
  refine (add_le_add t (u.compare m n a)).trans ?_
  linarith only [d,u.posδ]

theorem reference (m : e ∈ H) (n : w ∈ H) (a) :
    ‖S.res B (P.base e) (site w a)-S.res B (P.base e) (site e a)‖ ≤ 1000*δ := by
  unfold Sample.res
  rw [B.residual,B.residual,sub_sub_sub_cancel_left,norm_sub_rev,← map_sub,← map_sub]
  exact (B.contract _).trans ((B.contract _).trans (u.at_center m n a))

def axis (P : ListData S b K) (B : Scale R3) (e : Edge S) :=
  S.grad B (P.base e) (site e false)-S.grad B (P.base e) (site e true)

theorem angle_at (m : e ∈ H) (a) :
    2/10000 ≤ |inner ℝ (Frame.direction (axis P B e))
      (Frame.direction (S.res B (P.base e) (site e a)))| := by
  cases a
  · exact u.angle m false
  · have g := u.angle m true
    change 2/10000 ≤ |inner ℝ (Frame.direction
      (S.grad B (P.base e) (site e true)-S.grad B (P.base e) (site e false))) _| at g
    rw [← neg_sub _ (S.grad B (P.base e) (site e true)),Frame.direction,norm_neg,
      smul_neg,inner_neg_left,abs_neg] at g
    exact g

end Patch
end
end Voronoi.ContactOrder
