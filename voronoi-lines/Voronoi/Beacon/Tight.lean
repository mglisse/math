import Voronoi.Beacon.Wide

/-!
# Nearly parallel directions leave a large offset
-/

namespace Voronoi.Beacon

open Exponent Watch Propagation Steering
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


namespace Shadow
variable (p : Shadow f X A v d h)
include p

theorem faces (k : Tight u v d h) (z : |ε| = 1) (w : 0 ≤ ε * coord f (perp v X.q)) :
    Faces f (perp v X.q) ε := by
  apply points p.start _ p.off z w
  linarith only [p.toRay.lower k,p.own,p.ph,
    mul_le_mul_of_nonneg_right (small_arc p.start p.finish) p.ph.le]

theorem projected (k : Tight u v d h) (z : |ε| = 1) (w : 0 ≤ ε * coord f (perp v X.q))
    (y : |γ| = 1) (t : 0 ≤ γ*(coord f A.n - coord f X.n)) :
    turn X A*h ≤ 100 * ((γ*ε) * inner ℝ (A.n-X.n) (perp v X.q)) := by
  have b := projection p.start p.finish y t (p.faces k z w)
  linarith only [mul_le_mul_of_nonneg_left (p.toRay.lower k) p.positive.le,b,p.upper]

theorem tilted (k : Tight u v d h) :
    turn X A*h ≤ 100 * |inner ℝ (A.n-X.n) (perp v X.q)| := by
  obtain ⟨ε,z,w⟩ := sign (coord f (perp v X.q))
  obtain ⟨γ,y,t⟩ := sign (coord f A.n - coord f X.n)
  exact (p.projected k z w y t).trans
    (mul_le_mul_of_nonneg_left (signed_le (by rw [abs_mul,y,z,one_mul]) _) (by norm_num))

theorem ahead (k : Tight u v d h) (z : |ε| = 1) (w : 0 ≤ ε * coord f (perp v X.q))
    (t : 0 ≤ ε*(coord f A.n - coord f X.n)) :
    turn X A*h ≤ 100 * inner ℝ (A.n-X.n) (perp v X.q) := by
  have e : ε*ε = 1 := by rw [← sq,← sq_abs,z,one_pow]
  simpa only [e,one_mul] using p.projected k z w z t

end Shadow

end
end Voronoi.Beacon
