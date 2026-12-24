import Voronoi.Steering.Opposite

/-!
# One endpoint works simultaneously for the whole later arc
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


theorem choose (z : |γ| = 1) (t : 5 * ‖P‖ ≤ 9 * |coord f P|)
    (p : 100 * ‖P+Q‖ ≤ ‖P‖) : Faces f P γ ∨ Faces f Q γ := by
  rcases multiply z (coord f P) with e|e
  · exact Or.inl ⟨z,by linarith only [e,t,norm_nonneg P]⟩
  have n := norm_sub_le (P+Q) P
  rw [add_sub_cancel_left] at n
  have l : -(γ * (coord f P + coord f Q)) ≤ ‖P+Q‖ := by
    have r := abs_real_inner_le_norm (P+Q) f.e
    rw [f.norme,mul_one] at r
    rw [coord,coord,← inner_add_left,← neg_mul]
    exact (signed_le (by rw [abs_neg,z]) _).trans r
  exact Or.inr ⟨z,by linarith only [e,t,n,p,l,norm_nonneg P]⟩

namespace Scale
variable (s : Scale X v G K)
include s

theorem either (p : Pair X Y G) (l : 10^6 * X.len v ≤ length X v G K)
    (x : Cap f X) (r : rate X v ≤ 100 * K) (z : |γ| = 1) :
    Faces f (perp v X.q) γ ∨ Faces f (perp u Y.q) γ := by
  obtain ⟨_,h,q⟩ := s.field p l
  exact choose z (span x (s.slant h r) s.off) q

end Scale

end
end Voronoi.Steering
