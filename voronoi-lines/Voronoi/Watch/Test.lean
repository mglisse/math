import Voronoi.Watch.Bound

/-!
# A test using tangency at the original station
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

variable {A X₀ : Sphere u}

/-- The two sources of error in reading the perpendicular are
the old tangency and the change in the normal. -/
theorem magnitude (h : X₀.Tied v) (p : X₀.len v ≤ B)
    (l : X₀.len v ≤ 100 * X₀.r * |read A.n v|) :
    2 * |inner ℝ X₀.n (perp v X₀.q)| ≤ 100 * B * |read A.n v| := by
  apply le_of_mul_le_mul_left _ X₀.pos
  have b := mul_le_mul p l (show 0 ≤ X₀.len v from norm_nonneg _)
    ((show 0 ≤ X₀.len v from norm_nonneg _).trans p)
  linarith only [X₀.support h,b]

theorem test (c : Control A v X₀.q B L ε) (h : X₀.Tied v) (p : X₀.len v ≤ B)
    (l : X₀.len v ≤ 100 * X₀.r * |read A.n v|)
    (d : ‖A.n - X₀.n‖ * ‖perp v X₀.q‖ ≤ 100 * B * |read A.n v|)
    (room : B + |A.shift X₀.q| ≤ 1000*A.r*L) :
    ε*A.shift X₀.q ≤ 10^4 * B := by
  apply c.upper room
  have x := reading_le A.n X₀.n (perp v X₀.q)
  linarith only [x,d,magnitude h p l,neg_le_abs (inner ℝ A.n (perp v X₀.q)),
    mul_pos c.length c.nonzero]

theorem gain (c : Control A v X₀.q B L ε) (h : X₀.Tied v)
    (p : 10^6 * X₀.len v ≤ B)
    (l : X₀.len v ≤ 100 * X₀.r * |read A.n v|)
    (d : B * |read A.n v| ≤ 100 * inner ℝ (A.n-X₀.n) (perp v X₀.q))
    (room : B + |A.shift X₀.q| ≤ 1000*A.r*L) :
    ε*A.shift X₀.q ≤ -(B/2000) := by
  apply c.strong room
  rw [inner_sub_left] at d
  have q : X₀.len v ≤ B/10^6 := by linarith only [p]
  linarith only [d,magnitude h q l,neg_le_abs (inner ℝ X₀.n (perp v X₀.q)),
    mul_pos c.length c.nonzero]

end
end Voronoi.Watch
