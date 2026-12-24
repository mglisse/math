import Voronoi.Vane.Axis

/-!
# The exact norm of a turn is an accurate signed parameter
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

theorem step (h : Framed f A u) (x : inner ℝ u.u N = 0)
    (w : ‖N-f.N‖ = α) (v : A ≤ α) (y : ‖N‖ = 1) (a : α ≤ 1/10000)
    (p : 0 ≤ inner ℝ N f.T) : |inner ℝ N f.T-α| ≤ α/1000 := by
  have t := f.norm_bound (N-f.N)
  have g : inner ℝ (N-f.N) f.T = inner ℝ N f.T := by rw [inner_sub_left,f.NT,sub_zero]
  rw [g,abs_of_nonneg p,w] at t
  have b := abs_real_inner_le_norm (N-f.N) f.T
  rw [f.normT,w,mul_one,g,abs_of_nonneg p] at b
  rw [abs_le]
  have z : 0 ≤ α := w ▸ norm_nonneg _
  constructor <;> linarith only [t,b,z,pole y w a,axis h x w v]

theorem shape (h : Framed f A u) (x : inner ℝ u.u N = 0)
    (w : ‖N-f.N‖ = α) (v : A ≤ α) (y : ‖N‖ = 1) (a : α ≤ 1/10000)
    (p : 0 ≤ inner ℝ N f.T) : ‖N-f.V α 0‖ ≤ α/200 := by
  have t := f.norm_bound (N-f.V α 0)
  rw [inner_sub_left,inner_sub_left,inner_sub_left,f.VN,f.VT,f.Ve,sub_zero] at t
  have b := pole y w a
  have c := axis h x w v
  rw [inner_sub_left,f.NN] at b
  rw [inner_sub_left,f.Ne,sub_zero] at c
  have z : 0 ≤ α := w ▸ norm_nonneg _
  linarith only [t,step h x w v y a p,z,b,c]

end
end Voronoi.Vane
