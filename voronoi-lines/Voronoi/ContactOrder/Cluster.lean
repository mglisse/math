import Voronoi.ContactOrder.Steps

/-!
# An exact comparison of the two changes in station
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

variable {O N : R3} {k : Fin b}
open Height

def scale (δ : ℝ) := δ^2/1000000

theorem scale_pos (p : 0 < δ) : 0 < scale δ := by unfold scale; positivity
theorem scale_le (p : 0 < δ) (u : δ ≤ 1) : scale δ ≤ δ/1000 := by
  unfold scale
  nlinarith only [p,mul_le_mul_of_nonneg_left u p.le]

structure Cluster (P : ListData S b K) (H : Finset (Edge S)) (O N : R3) (δ : ℝ) : Prop where
  unit : ‖N‖ = 1
  pos : 0 < δ
  small : δ ≤ 1
  close : ∀ e ∈ H, ∀ k a, ‖P.Q e a-O‖ ≤ scale δ*P.A.lo k
  aim : ∀ e ∈ H, ∀ k a, ‖P.N e a-N‖ ≤ scale δ*P.A.lo k
  chord : ∀ e ∈ H, ∀ k, P.D e ≤ scale δ*P.A.lo k

namespace ListData.Valid
variable (u : P.Valid H L)
include u

theorem cost (h : e ∈ H) (k) (a) : 0 < ‖P.V e k a‖ :=
  (P.A.lo_pos k).trans_le (u.length _ h k a).1

theorem change (h : e ∈ H) (k) : |P.r1 e k-P.r0 e| ≤ 1 := by
  have x := u.start h
  have y := u.later h k
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2]

theorem station (h : e ∈ H) (k) (a) :
    ‖S.Q (P.next e k) (site e (!a))-P.Q e (!a)‖^2 ≤
      ‖S.Q (P.next e k) (site e a)-P.Q e a‖^2 + 2*‖P.V e k a‖*P.D e + (P.D e)^2 := by
  have eq := support_move ((u.core _ h).direct a) ((u.outer _ h k).direct a)
  change 2*inner ℝ (P.V e k a) (P.Q e (!a)-P.Q e a)+
    ((P.r1 e k-P.r0 e)/P.r0 e)*‖P.Q e (!a)-P.Q e a‖^2 =
    ‖S.Q (P.next e k) (site e a)-P.Q e a‖^2 -
    ‖S.Q (P.next e k) (site e (!a))-P.Q e (!a)‖^2 at eq
  have g := (abs_le.mp (abs_real_inner_le_norm (P.V e k a) (P.Q e (!a)-P.Q e a))).1
  rw [P.D_eq] at eq g
  have v : -1 ≤ (P.r1 e k-P.r0 e)/P.r0 e := by
    rw [le_div_iff₀ (u.pos h)]
    linarith only [(u.later h k).1]
  linarith only [eq,g,mul_le_mul_of_nonneg_right v (sq_nonneg (P.D e))]

end ListData.Valid

theorem station_bound {x y t d : ℝ} (a : 0 < δ) (b : δ ≤ 1) (p : 0 < t) (q : 0 ≤ d)
    (u : d ≤ scale δ*t) (v : y^2 ≤ x^2 + 2*t*d+d^2) (z : 0 ≤ x)
    (m : x ≤ δ*t/32) : y ≤ δ*t/16 := by
  have h := u.trans (mul_le_mul_of_nonneg_right (scale_le a b) p.le)
  have f : d ≤ t := by linarith only [h,p,mul_le_mul_of_nonneg_right b p.le]
  unfold scale at u
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [v,mul_le_mul_of_nonneg_right f q,mul_le_mul_of_nonneg_right u p.le,
    pow_le_pow_left₀ z m 2,sq_nonneg (δ*t)]

end
end Voronoi.ContactOrder
