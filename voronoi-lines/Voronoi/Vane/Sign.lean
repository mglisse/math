import Voronoi.Vane.Shape

/-!
# One choice of sign suffices for both nearby contacts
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

theorem aim {r : Bool} (h : Framed f A u) (x : inner ℝ u.u N = 0)
    (w : ‖N-f.N‖ = α) (y : ‖N‖ = 1) (a : α ≤ 1/10000)
    (p : face f N = r) (s : 0 < α) (v : 8*A ≤ α) (z : 8*α ≤ B)
    (t : dist P N ≤ α/200) :
    Aim (turn f r) A B P α := by
  subst r
  have g := shape (framed h (face f N)) x
    (by rw [turn_N]; exact w : ‖N-(turn f (face f N)).N‖ = α)
    (by linarith only [v,s]) y a (forward ..)
  refine ⟨s,v,z,by linarith only [a],?_⟩
  rw [dist_eq_norm] at t
  exact (norm_sub_le_norm_sub_add_norm_sub P N _).trans (by linarith only [t,g])

theorem framed_low (h : Framed f A u) (w : A ≤ B) : Framed f B u :=
  ⟨h.axis,h.tilt.trans (mul_le_mul_of_nonneg_left w accurate.le)⟩

theorem at_pole (u : Site R3) (o : inner ℝ u.u N = 0)
    (x : ‖u.u-f.e‖ ≤ accuracy) (d : dist N f.N ≤ accuracy*A) :
    Framed f A u := by
  refine ⟨x,?_⟩
  have b := abs_real_inner_le_norm u.u (N-f.N)
  rw [inner_sub_right,o,zero_sub,abs_neg,u.unit,one_mul] at b
  rw [dist_eq_norm] at d
  exact b.trans d

end
end Voronoi.Vane
