import Voronoi.BoxAngles.Frame

/-!
# Both choices of origin are in a fixed ball
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

theorem Far.span (w : Far S i j x y D c) :
    chord S i x y ≤ 402*D := by
  rw [chord,dist_eq_norm]
  linarith only [norm_sub_le (S.Q i x) (S.Q i y),w.start x (.inl rfl),w.start y (.inr rfl)]

theorem Far.short (w : Far S i j x y D c) :
    chord S i x y ≤ S.r i := by
  linarith only [w.span,w.large,w.posD]

theorem Far.origins (w : Far S i j x y D c) :
    ‖origin S i x y‖ ≤ 603*D := by
  have d := shift_dist w.core
  rw [dist_eq_norm] at d
  linarith only [d,w.span,w.start x (.inl rfl),
    norm_le_norm_sub_add (origin S i x y) (S.Q i x)]

theorem Far.feet (w : Far S i j x y D c) (s : ‖O‖ ≤ 603*D)
    (e : u = x ∨ u = y) :
    (S.r j)⁻¹ * dist (S.Q j u) O ≤ c*turn S i j x := by
  rw [inv_mul_eq_div,div_le_iff₀ (S.positive_r _ w.hit.mem),dist_eq_norm]
  linarith only [norm_sub_le (S.Q j u) O,w.finish u e,s,w.small,w.posD]

end
end Voronoi.BoxAngles
