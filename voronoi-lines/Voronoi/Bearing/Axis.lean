import Voronoi.Arena.Cross
import Voronoi.Watch.Sphere

/-!
# Vectors nearly normal to the axis
-/

namespace Voronoi.Bearing

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {F : Fin n → ι → ℝ}

def Across (f : Frame R3) (V : R3) := |inner ℝ V f.e| ≤ ‖V‖/100

theorem small : accuracy ≤ 1/10000 := tiny.trans (by norm_num [Departure.tol])

theorem framed (x : Framed f A u) : Angular.Small f u accuracy A :=
  ⟨x.axis,x.tilt⟩

theorem across (x : Framed f A u) (o : inner ℝ u.u V = 0) : Across f V := by
  have t := (abs_real_inner_le_norm (u.u-f.e) V).trans
    (mul_le_mul_of_nonneg_right (x.axis.trans small) (norm_nonneg _))
  rw [inner_sub_left,o,zero_sub,abs_neg,real_inner_comm] at t
  unfold Across
  linarith only [t,norm_nonneg V]

theorem offset (x : Framed f A u) (O : R3) : Across f (Watch.perp u O) :=
  across x (Watch.perp_orth u O)

theorem direction (x : Framed f A u) (y : Framed f A v) : Across f (u.u-v.u) := by
  have t := (Angular.du_e (framed x) (framed y)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  unfold Across
  linarith only [t,norm_nonneg (u.u-v.u)]

/-- A slightly wider tolerance also covers orthogonal projections
onto the normal plane of another line. -/
structure Cone (f : Frame R3) (A B : ℝ) (N : R3) (α : ℝ) : Prop where
  pos : 0 < α
  start : 8*A ≤ α
  stop : 8*α ≤ B
  small : α ≤ 1/100
  error : ‖N-f.V α 0‖ ≤ α/20

theorem cone (h : Aim f A B N α) : Cone f A B N α :=
  ⟨h.pos,h.start,h.stop,h.small,by linarith only [h.error,h.pos]⟩

theorem Cone.err (h : Cone f A B N α) (V : R3) :
    |inner ℝ N V - Axial.view f α V| ≤ α*‖V‖/20 := by
  rw [Axial.view_eq,real_inner_comm (f.V α 0),← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (by
    linarith only [mul_le_mul_of_nonneg_right h.error (norm_nonneg V)])

end
end Voronoi.Bearing
