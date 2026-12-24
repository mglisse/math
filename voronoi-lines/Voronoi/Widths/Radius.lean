import Voronoi.Widths.Turn
import Voronoi.Stations.Costs

/-!
# Using the first pressure against the width at the second visit
-/

namespace Voronoi.Widths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder ShortPairs Soft
variable {o : Bool} {a₁ b₁ h : ℝ}

theorem pressure (g : Measurements S a t) (b : S.Hit i x y) (f : S.Hit j x y)
    (near : 2*‖S.Q i x-S.Q j x‖ ≤ S.d i) (gap : 64*S.r i ≤ S.r j) :
    t i ≤ 16*(S.r i*angle S i j x) := by
  obtain ⟨z,e,h₀⟩ := Travel.distant b.mem x
  have p := S.positive_d _ b.mem
  have h := ShortPairs.lower b.mem f.mem b.left f.left e (by linarith only [h₀,near]) gap
  have u : ‖side S i x z‖ ≤ a i*S.d i := (g.band _ b.mem).2 _ b.left _ e
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (S.positive_r _ b.mem).le)
    (show 0 ≤ angle S i j x from norm_nonneg _)
  rw [← ShortPairs.angle] at h
  apply le_of_mul_le_mul_right _ (mul_pos (g.pa _ b.mem) p)
  linarith only [h,c,Stations.pressure_identity g b.mem,pow_le_pow_left₀ p.le h₀ 2]

/-- A radius test in which the right side can involve the widths
at two entirely different aspect ratios. -/
theorem obstruction (g : Measurements S a t) (b : S.Hit i x y) (f : S.Hit j x y)
    (near : 2*‖S.Q i x-S.Q j x‖ ≤ S.d i) (gap : 64*S.r i ≤ S.r j)
    (cap : Chords.slope S x y ≤ 1/2) (small : angle S i j x ≤ 1)
    (p : 0 < size S j x y) :
    size S j x y * t i ≤ 256 * (S.d i * length S i x y + length S j x y ^ 2) := by
  have h := pressure g b f near gap
  have r := S.positive_r _ b.mem
  have l := turn b f cap small p (by linarith only [gap,r])
  have d : length S i x y ≤ S.d i := Aspect.span b.mem b.left b.right
  linarith only [mul_le_mul_of_nonneg_left h p.le,l,sq_nonneg (length S j x y),
    mul_le_mul_of_nonneg_right (show length S i x y + ‖S.Q i x-S.Q j x‖ ≤ 2*S.d i by
      linarith only [near,d,norm_nonneg (S.Q i x-S.Q j x)]) (length_pos b).le]

end
end Voronoi.Widths
