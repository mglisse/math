import Voronoi.Bracket.Middle

/-!
# Parallel distinct sites have nonzero offset
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}
open Arena
variable {f : Frame R3} {A B C D G L ω : ℝ}
variable {χ : Option ℕ} {S : Sample R3 χ} {x y : S.label}

theorem separate (d : x ≠ y) (t : (S.L x).foot Z = Z) :
    Separate (S.L x) (S.L y) Z := by
  intro g h
  have e : (S.L x).foot Z = (S.L y).foot Z :=
    t.trans (sub_eq_zero.mp (norm_eq_zero.mp h)).symm
  have c := sub_eq_zero.mp (norm_eq_zero.mp g)
  cases χ with
  | none => exact S.skew.disjoint _ _ d _ _ e
  | some _ =>
    have w := S.sites x y d Z e
    rw [c,Site.direction_sq,abs_one] at w
    exact (lt_irrefl _ w)

end
end Voronoi.Bracket
