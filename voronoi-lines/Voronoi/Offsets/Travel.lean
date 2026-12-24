import Voronoi.Offsets.Project
import Voronoi.Precision.Geometry

/-!
# A small turn forces motion linear in the radius ratio
-/

namespace Voronoi.Offsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

theorem flight_algebra (p : 0 < d) (q : 0 < r) (s : 0 < c) (u : d = T*c)
    (b : 1000*r ≤ R) (a : 100000*r*θ ≤ T)
    (v : A*r = R*(d/2)) :
    64*d ≤ A ∧ 16*r*θ*(6*c) ≤ d/2 ∧ 1024*R*θ*(c*d) ≤ A^2 := by
  have large : 500*d ≤ A := by
    apply le_of_mul_le_mul_right _ q
    linarith only [v,mul_le_mul_of_nonneg_right b p.le]
  have low : 100000*r*θ*c ≤ d := by linarith only [u,mul_le_mul_of_nonneg_right a s.le]
  refine ⟨by linarith only [large,p],by linarith only [low,p],?_⟩
  apply le_of_mul_le_mul_right _ q
  have k := mul_le_mul_of_nonneg_right low (mul_nonneg (by linarith only [q,b] : 0 ≤ R) p.le)
  linarith only [k,congrArg (fun w : ℝ => w*A) v,
    mul_le_mul_of_nonneg_right large (mul_nonneg (by linarith only [q,b] : 0 ≤ R) p.le),
    mul_nonneg (by linarith only [q,b] : 0 ≤ R) (sq_nonneg d)]

theorem fly (g : Measurements S a t) (mi : i ∈ S.M) (mx : x ∈ i)
    (mj : j ∈ S.M) (nx : x ∈ j) (thin : 100*a i ≤ 1)
    (same : ∀ z ∈ i, ‖(S.L z).u-(S.L x).u‖ ≤ 1/2)
    (more : 1000*S.r i ≤ S.r j)
    (turn : 100000*S.r i*angle S i j x ≤ t i) :
    S.r j*S.d i ≤ 64*‖S.Q j x-S.Q i x‖*S.r i := by
  obtain ⟨z,f⟩ := Travel.arm mi x
  have r := S.positive_r _ mi
  have d := S.positive_d _ mi
  let A := S.r j*(S.d i/2)/S.r i
  have eq : A*S.r i = S.r j*(S.d i/2) := div_mul_cancel₀ _ r.ne'
  obtain ⟨big,lt,tk⟩ := flight_algebra d r (g.pa _ mi) (g.size _ mi) more turn eq
  have v := same z f.mem
  have q := Precision.both g mi f.mem mx
  rw [Flight.gap_small (S.L z).unit (S.L x).unit (by linarith only [v])] at q
  have e : Flight.Jump S i j x z (S.d i/2) A := by
    refine ⟨mi,mj,mx,nx,f.mem,by positivity,eq,?_,
      Flight.along g (by linarith only [thin]) (by norm_num) mi mx f.mem f.big,?_,?_⟩
    · linarith only [big,Aspect.span mi mx f.mem]
    · exact (mul_le_mul_of_nonneg_left q (by positivity)).trans lt
    · exact (mul_le_mul_of_nonneg_left (g.across mi mx f.mem)
        (by have := S.positive_r _ mj; positivity)).trans tk
  linarith only [eq,mul_le_mul_of_nonneg_right (e.distance v) r.le]

end
end Voronoi.Offsets
