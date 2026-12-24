import Voronoi.Vane.Frame

/-!
# A turn has small components on the pole and the line axis
-/

namespace Voronoi.Vane

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {g : Frame R3} {C D H L : ℝ} {a₁ a₂ : Fin n → ℝ}

theorem pole (x : ‖N‖ = 1) (w : ‖N-f.N‖ = α) (a : α ≤ 1/10000) :
    |inner ℝ (N-f.N) f.N| ≤ α/10000 := by
  have t := congrArg (· ^ (2:ℕ)) w
  dsimp only at t
  rw [norm_sub_sq_real,f.normN,x] at t
  rw [inner_sub_left,f.NN,abs_le]
  have z : 0 ≤ α := w ▸ norm_nonneg _
  constructor <;> linarith only [t,mul_le_mul_of_nonneg_right a z,sq_nonneg α,z]

theorem axis (h : Framed f A u) (x : inner ℝ u.u N = 0)
    (w : ‖N-f.N‖ = α) (v : A ≤ α) : |inner ℝ (N-f.N) f.e| ≤ α/5000 := by
  have t := (abs_real_inner_le_norm (u.u-f.e) (N-f.N)).trans
    (mul_le_mul_of_nonneg_right (h.axis.trans Bearing.small) (norm_nonneg _))
  rw [inner_sub_left,inner_sub_right,x,zero_sub,w,real_inner_comm (N-f.N) f.e] at t
  have z : 0 ≤ α := w ▸ norm_nonneg _
  have g := h.tilt.trans ((mul_le_mul_of_nonneg_left v accurate.le).trans
    (mul_le_mul_of_nonneg_right Bearing.small z))
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp g).1,(abs_le.mp g).2]

end
end Voronoi.Vane
