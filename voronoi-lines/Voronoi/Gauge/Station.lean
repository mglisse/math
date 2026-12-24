import Voronoi.Gauge.Vector

/-!
# The two effects of changing the station
-/

namespace Voronoi.Gauge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Steering
variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem signed (X A : Sphere u) (v : Site R3) :
    |inner ℝ A.n (perp v A.q)-inner ℝ A.n (perp v X.q)| =
      dist X.q A.q*|read u.u v| * |read A.n v| := by
  rw [A.shift_read v X.onLine,add_sub_cancel_left,abs_mul,abs_mul,A.shift_norm X.onLine,
    dist_comm,dist_eq_norm]

theorem local_read (X : Sphere u) (a : A.Tied v) (g : gap u v ≤ 1) :
    |inner ℝ A.n (perp v X.q)| ≤ (A.len v + dist X.q A.q)*rate A v := by
  have t := align u v g
  have b := signed X A v
  rw [abs_of_nonneg (by linarith only [t.1] : 0 ≤ read u.u v)] at b
  have l := mul_le_mul (mul_le_of_le_one_right (dist_nonneg (x:=X.q) (y:=A.q)) t.2)
    (abs_le_rate A v) (abs_nonneg _) dist_nonneg
  have w := abs_sub (inner ℝ A.n (perp v A.q))
    (inner ℝ A.n (perp v A.q)-inner ℝ A.n (perp v X.q))
  rw [sub_sub_cancel,b] at w
  linarith only [w,support a,l]

theorem reverse_read (x : X.Tied v) (A : Sphere u) :
    |inner ℝ A.n (perp v X.q)| ≤ X.len v*rate X v + turn X A*‖perp v X.q‖ := by
  have a := abs_real_inner_le_norm (A.n-X.n) (perp v X.q)
  rw [inner_sub_left] at a
  have t := abs_add_le (inner ℝ A.n (perp v X.q) - inner ℝ X.n (perp v X.q))
    (inner ℝ X.n (perp v X.q))
  rw [sub_add_cancel] at t
  unfold turn
  linarith only [a,t,support x]

theorem station (x : X.Tied v) (a : A.Tied v) (g : gap u v ≤ 1)
    (l : rate A v ≤ 2*|read A.n v|) :
    dist X.q A.q*rate A v ≤ 4*(X.len v*rate X v + turn X A*‖perp v X.q‖ + A.len v*rate A v) := by
  have b := (signed X A v).symm.le.trans (abs_sub ..)
  have t := (align u v g).1
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (abs_nonneg (read A.n v)))
    (dist_nonneg (x:=X.q) (y:=A.q))
  rw [abs_of_nonneg (by linarith only [t] : 0 ≤ read u.u v)] at b
  linarith only [z,b,support a,reverse_read x A,mul_le_mul_of_nonneg_left l
    (dist_nonneg (x:=X.q) (y:=A.q))]

end
end Voronoi.Gauge
