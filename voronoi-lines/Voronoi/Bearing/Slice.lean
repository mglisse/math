import Voronoi.Bearing.Axis

/-!
# Projecting a normal onto the normal plane of a nearby line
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

def slice (u : Site R3) (N : R3) := N - inner ℝ u.u N • u.u

theorem orth (u : Site R3) (N : R3) : inner ℝ u.u (slice u N) = 0 := by
  rw [slice,inner_sub_right,real_inner_smul_right,u.direction_sq,mul_one,sub_self]

theorem dot (u : Site R3) (N V : R3) :
    inner ℝ (slice u N) V = inner ℝ N V - inner ℝ u.u N * inner ℝ u.u V := by
  rw [slice,inner_sub_left,real_inner_smul_left]

theorem fixed (o : inner ℝ u.u V = 0) : slice u V = V := by
  rw [slice,o,zero_smul,sub_zero]

theorem constant (o : inner ℝ u.u N = 0) (V : R3) :
    inner ℝ N (slice u V) = inner ℝ N V := by
  rw [slice,inner_sub_right,real_inner_smul_right,real_inner_comm u.u N,o,mul_zero,sub_zero]

theorem tilt (h : Aim f A B N α) (x : Framed f A u) : |inner ℝ u.u N| ≤ α/50 := by
  have t := (abs_real_inner_le_norm u.u (N-f.V α 0)).trans
    (mul_le_mul_of_nonneg_left h.error (norm_nonneg _))
  rw [u.unit,one_mul,inner_sub_right] at t
  have b : Angular.Small f u accuracy α :=
    ⟨x.axis,x.tilt.trans (mul_le_mul_of_nonneg_left
      (by linarith only [h.start,h.pos]) accurate.le)⟩
  have v := b.atV h.pos.le (show |(0:ℝ)| ≤ accuracy*α by
    rw [abs_zero]; exact mul_nonneg accurate.le h.pos.le)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp v).1,(abs_le.mp v).2,
    mul_le_mul_of_nonneg_right small h.pos.le,h.pos]

theorem project (h : Aim f A B N α) (x : Framed f A u) :
    Cone f A B (slice u N) α := by
  refine ⟨h.pos,h.start,h.stop,h.small,?_⟩
  rw [slice,sub_right_comm]
  apply le_trans (norm_sub_le _ _)
  rw [norm_smul,Real.norm_eq_abs,u.unit,mul_one]
  linarith only [h.error,tilt h x,h.pos]

end
end Voronoi.Bearing
