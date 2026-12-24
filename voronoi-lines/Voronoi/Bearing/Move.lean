import Voronoi.Bearing.Order

/-!
# Motion between separated angular ranges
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

variable {C D : ℝ}

theorem gap (x : Axial.Windows patternFormat l z) (t : p < q)
    (a : Cone f (l p) (z p) N α) (b : Cone f (l q) (z q) P β) : 6400*α ≤ β := by
  linarith only [a.stop,x.gap t,b.start]

theorem Cone.pole (a : Cone f A B N α) : ‖N-f.N‖ ≤ 11*α/10 := by
  have w : ‖f.V α 0-f.N‖ = α := by
    rw [Frame.V,zero_smul,add_zero,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg a.pos.le,f.normT,mul_one]
  have z := dist_triangle N (f.V α 0) f.N
  simp only [dist_eq_norm] at z
  linarith only [z,a.error,w,a.pos]

theorem Cone.axis (a : Cone f A B N α) :
    9/10 ≤ inner ℝ N f.N ∧ inner ℝ N f.N ≤ 11/10 := by
  have e := a.err f.N
  rw [Axial.view,f.NN,f.NT,mul_zero,add_zero,f.normN,mul_one] at e
  constructor <;> linarith only [a.small,(abs_le.mp e).1,(abs_le.mp e).2]

theorem Cone.turn (a : Cone f A B N α) :
    9*α/10 ≤ inner ℝ N f.T ∧ inner ℝ N f.T ≤ 11*α/10 := by
  have e := a.err f.T
  rw [Axial.view,f.TN,f.TT,mul_one,zero_add,f.normT,mul_one] at e
  constructor <;> linarith only [a.pos,(abs_le.mp e).1,(abs_le.mp e).2]

theorem move (a : Cone f A B N α) (b : Cone f C D P β) (g : 10*α ≤ β) :
    β/2 ≤ ‖P-N‖ ∧ ‖P-N‖ ≤ 2*β := by
  have t := (le_abs_self _).trans (abs_real_inner_le_norm (P-N) f.T)
  rw [inner_sub_left,f.normT,mul_one] at t
  have v := dist_triangle P f.N N
  rw [dist_comm f.N N,dist_eq_norm,dist_eq_norm,dist_eq_norm] at v
  exact ⟨by linarith only [t,a.turn.2,b.turn.1,g,a.pos],
    by linarith only [v,a.pole,b.pole,g,a.pos]⟩

theorem near (a : Cone f A B N α) (V : R3) :
    |inner ℝ N V - inner ℝ V f.N| ≤ ‖V‖/50 := by
  rw [real_inner_comm f.N V,← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans
    (by linarith only [mul_le_mul_of_nonneg_right a.pole (norm_nonneg V),
      mul_le_mul_of_nonneg_right a.small (norm_nonneg V),norm_nonneg V])

end
end Voronoi.Bearing
