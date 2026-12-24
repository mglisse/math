import Voronoi.Midpoints.Region

/-!
# The effect of changing the contact normal on a thin chord
-/

namespace Voronoi.Midpoints

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}

namespace View
variable (p : View S a i x y D B) (q : View S a j x y D B)
include p q

theorem close (move : 10*‖S.Q j x-S.Q i x‖ ≤ D) :
    ‖motion S i j x y‖ ≤ 3*D := by
  have v := p.upper
  have w := q.upper
  unfold length at v w
  have e : motion S i j x y = (S.Q j y-S.Q j x)-(S.Q i y-S.Q i x)+
      (2:ℕ) • (S.Q j x-S.Q i x) := by
    unfold motion
    abel
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [two_nsmul]
  linarith only [v,w,move,p.pos,norm_add_le (S.Q j x-S.Q i x) (S.Q j x-S.Q i x),
    norm_sub_le (S.Q j y-S.Q j x) (S.Q i y-S.Q i x)]

theorem midpoint (move : 10*‖S.Q j x-S.Q i x‖ ≤ D) (r : S.r j ≤ S.r i)
    (u : S.r j*angle S i j x ≤ 100000000*B*D)
    (wi : Powers.width S i x y ≤ H) (wj : Powers.width S j x y ≤ H) :
    ‖motion S i j x y‖ ≤ 2000000000*B^2*H := by
  have b := p.one
  have d := p.pos
  have n : 0 ≤ H := ((norm_nonneg _).trans (le_max_left ..)).trans wi
  have h := mul_le_mul_of_nonneg_right b d.le
  rcases le_total (2*H) (length S j x y) with l|l
  · have a := bound p.hit q.hit r wi wj l
    have v : ‖motion S i j x y‖*length S j x y ≤ 2000000000*B*H*D := by
      have m : S.r j*angle S i j x + length S i x y + length S j x y ≤
          200000000*B*D := by linarith only [p.upper,q.upper,h,u,d]
      linarith only [a,mul_le_mul_of_nonneg_left m n]
    apply le_of_mul_le_mul_right _ d
    linarith only [mul_le_mul_of_nonneg_left q.reach (norm_nonneg (motion S i j x y)),
      mul_le_mul_of_nonneg_left v (zero_le_one.trans b)]
  have k := mul_le_mul_of_nonneg_left l (zero_le_one.trans b)
  have f : B*H ≤ B^2*H := mul_le_mul_of_nonneg_right (by nlinarith only [b]) n
  linarith only [p.close q move,q.reach,k,d,f]

theorem vector (r : S.r j ≤ S.r i) (u : S.r j*angle S i j x ≤ 100000000*B*D)
    (wi : Powers.width S i x y ≤ H) (wj : Powers.width S j x y ≤ H) :
    ‖deviation S i j x y‖ ≤ 500000000*B^2*H := by
  have b := p.one
  have n : 0 ≤ H := ((norm_nonneg _).trans (le_max_left ..)).trans wi
  have h := mul_le_mul_of_nonneg_right u (Bundle.gap_nonneg (S.L x).u (S.L y).u)
  have a := mul_le_mul_of_nonneg_left p.gap (zero_le_one.trans b)
  have z : 1 ≤ B^2 := one_le_pow₀ b
  linarith only [h,a,difference p.hit q.hit r wi wj,
    mul_le_mul_of_nonneg_left wi (sq_nonneg B),mul_le_mul_of_nonneg_right z n,n]

end View

end
end Voronoi.Midpoints
