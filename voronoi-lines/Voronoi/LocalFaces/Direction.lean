import Voronoi.Vane.Aim
import Voronoi.Exponent.Mesh

/-!
# The direction of a secant identifies the side of a turn
-/

namespace Voronoi.LocalFaces

open Finset Exponent Exponent.Nearest Departure Arena Timeline
open scoped Classical
noncomputable section

variable {f : Frame R3} {α β : ℝ} {X Y N T P Q : R3}
variable {ι : Type} {E V : Finset ι} {u v : ι → Site R3} {A B : ι}
variable {n m k : ℕ} {Y₀ : Fin n → ι → R3} {d : Fin n → ι → ℝ}
variable {i j : Fin n} {t : Fin m ↪o Fin n}

theorem direction (a : 0 < α) (w : ‖Y-f.N‖ = α)
    (x : 10*‖X-f.N‖ ≤ α) (h : α-α/1000 ≤ inner ℝ Y f.T) :
    0 < ‖Y-X‖ ∧ 3/4 ≤ inner ℝ (Frame.direction (Y-X)) f.T := by
  have b := abs_real_inner_le_norm (X-f.N) f.T
  rw [inner_sub_left,f.NT,sub_zero,f.normT,mul_one] at b
  have l := norm_sub_le_norm_sub_add_norm_sub Y f.N X
  rw [norm_sub_rev f.N X,w] at l
  have g := norm_sub_le_norm_sub_add_norm_sub Y X f.N
  rw [w] at g
  have p : 0 < ‖Y-X‖ := by linarith only [g,x,a]
  refine ⟨p,?_⟩
  rw [Frame.direction,real_inner_smul_left,inner_sub_left,le_inv_mul_iff₀ p]
  linarith only [h,(abs_le.mp b).2,l,x,a]

theorem same {a b : Bool} (x : 3/4 ≤ inner ℝ P (Vane.turn f a).T)
    (y : 3/4 ≤ inner ℝ Q (Vane.turn f b).T) (z : ‖P-Q‖ < 1) : a = b := by
  have t := abs_real_inner_le_norm (P-Q) f.T
  rw [inner_sub_left,f.normT,mul_one,abs_le] at t
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [Vane.turn,Bool.false_eq_true,↓reduceIte,inner_neg_right] at x y
    linarith only [x,y,t.1,t.2,z]

end
end Voronoi.LocalFaces
