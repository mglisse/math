import Voronoi.Opposite.Square

/-!
# Detecting nonparallel directions from a single chord
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y : S.label}

/-- Every transverse width used at a marked pair is positive,
including for intersecting lines. -/
theorem side_pos (e : S.Hit i x y) : 0 < ‖side S i x y‖ := by
  apply norm_pos_iff.mpr
  intro b
  apply different e.symm
  have a : (S.L x).atStation ((S.L x).station (S.Q i y)) = S.Q i y :=
    (sub_eq_zero.mp b).symm
  exact a.symm.trans ((S.L x).eq_closest (S.X i) _ (by
    rw [a]
    exact congrArg (fun z : ℝ => z^2) ((S.s.mark _ e.mem).wins.radius e.right e.left)))

theorem parallel (z : Chords.slope S x y = 0) : ‖side S i y x‖ = length S i x y := by
  have e : (S.L y).u = (S.L x).u := sub_eq_zero.mp (norm_eq_zero.mp z)
  have w : (S.L y).station (S.Q i x) = (S.L y).station (S.X i) := by
    rw [Site.station,Site.station,e]
    exact (S.L x).station_at _
  unfold side Site.residual length
  rw [Site.foot,w]
  exact norm_sub_rev _ _

theorem slant (e : S.Hit i x y) (axial : 10*‖side S i y x‖ ≤ length S i x y) :
    0 < Chords.slope S x y := by
  rcases (Chords.slope_nonneg S x y).eq_or_lt with h|h
  · rw [parallel h.symm] at axial
    linarith only [axial,length_pos e]
  exact h

end
end Voronoi.ShortPairs
