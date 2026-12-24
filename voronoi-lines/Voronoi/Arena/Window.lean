import Voronoi.Arena.Ray

/-!
# A cone of directions leaves space for shifting the origin
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

structure Aim (f : Frame R3) (A B : ℝ) (N : R3) (α : ℝ) : Prop where
  pos : 0 < α
  start : 8*A ≤ α
  stop : 8*α ≤ B
  small : α ≤ 1/100
  error : ‖N-f.V α 0‖ ≤ α/100

theorem error (u : Aim f A B N α) (pr : 0 < r)
    (e : X-Q = r • N) (d : dist Q O ≤ accuracy*(r*α)) :
    ‖X-O-r • f.V α 0‖ ≤ r*α/10 := by
  have t := mul_le_mul_of_nonneg_right tiny (mul_pos pr u.pos).le
  unfold Departure.tol at t
  rw [dist_eq_norm] at d
  rw [show X-O-r • f.V α 0 = Q-O+r • (N-f.V α 0) by rw [smul_sub,←e]; module]
  apply le_trans (norm_add_le ..)
  rw [norm_smul,Real.norm_of_nonneg pr.le]
  linarith only [mul_le_mul_of_nonneg_left u.error pr.le,d,t,mul_pos pr u.pos]

theorem components (b : ‖X-O-r • f.V α 0‖ ≤ r*α/10) :
    |depth f O X-r| ≤ r*α/10 ∧ |side f O X-r*α| ≤ r*α/10 ∧
    |inner ℝ (X-O) f.e| ≤ r*α/10 := by
  have z (v) (m : ‖v‖ = 1) := (abs_real_inner_le_norm (X-O-r • f.V α 0) v).trans
    (show ‖X-O-r • f.V α 0‖ * ‖v‖ ≤ r*α/10 by rw [m,mul_one]; exact b)
  simp only [inner_sub_left (𝕜:=ℝ) (X-O),real_inner_smul_left] at z
  exact ⟨by simpa only [depth,f.VN,mul_one] using z _ f.normN,
    by simpa only [side,f.VT] using z _ f.normT,
    by simpa only [f.Ve,mul_zero,sub_zero] using z _ f.norme⟩

end
end Voronoi.Arena
