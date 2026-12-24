import Voronoi.Lever.Wide

/-!
# Interpolation of the long reading from the outside observations
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

theorem weight (j : Long E v ε D) (k : Long F v ε R)
    (b : Between E.n A.n F.n) (a : ‖u.u-v.u‖ ≤ 1) (l : D ≤ W) (r : R ≤ W)
    (t : ‖F.q-E.q‖ ≤ 10*W) :
    |inner ℝ A.n (perp v E.q)| ≤ 20*W*(ε*read A.n v) := by
  have x := j.origin E.onLine a l (by
    rw [E.shift_norm E.onLine,sub_self,norm_zero]
    linarith only [l,j.pos])
  have y := k.origin E.onLine a r (by rw [F.shift_norm E.onLine]; exact t)
  have f (N : R3) : inner ℝ N (ε • v.u) = ε*read N v :=
    real_inner_smul_right _ _ _
  rw [← f] at x y ⊢
  exact b.bound _ _ _ x y

/-- All stations are expressed on the common first line.
The order between the second labels is tested at A. -/
structure Compare (A : Sphere u) (v w : Site R3) (ε α : ℝ) : Prop where
  near : ‖u.u-v.u‖ ≤ 1
  next : ‖u.u-w.u‖ ≤ 1
  first : α*‖u.u-v.u‖ ≤ 4*(ε*read A.n v)
  second : α*‖u.u-w.u‖ ≤ 4*(ε*read A.n w)
  order : ε*read A.n v ≤ ε*read A.n w

theorem Compare.positive (g : Compare A v w ε α) (x : Long A v ε d) :
    0 < ε*read A.n w := x.positive.trans_le g.order

theorem compare_same (h : Long A v ε d) (x : ‖u.u-v.u‖ ≤ 1)
    (z : α*‖u.u-v.u‖ ≤ 4*|read A.n v|) : Compare A v v ε α := by
  rw [← h.abs] at z
  exact ⟨x,x,z,z,le_rfl⟩

end
end Voronoi.Lever
