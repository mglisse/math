import Voronoi.Bracket.Test

/-!
# The lower station estimate on the original sample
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
variable {i : Finset S.label}

theorem Test.lower (t : Test f C D ε (S.L x) (S.L y) Z)
    (mi : i ∈ S.M) (mx : x ∈ i) (d : x ≠ y)
    (h : Aim f C D (normal S i x) β)
    (l : 100*M ≤ S.r i*β) (m : ‖perp (S.L y) Z‖ ≤ M)
    (w : 100*dist (S.Q i x) Z ≤ S.r i*β)
    (p : Side f A B α (S.L x) (S.L y) Z X M ε)
    (r : Side f G L ω (S.L x) (S.L y) Z Y M ε)
    (g : 10*α ≤ β) (j : 10*β ≤ ω) :
    -(10*M) ≤ ε*((S.L x).station (S.Q i x) - (S.L x).station Z) := by
  apply Bracket.middle (atMark mi mx) t.left t.right h t.base (at_safe mi mx y) t.sign l m _
    (t.order h) t.offset (separate d t.base) p r g j
  rw [Sphere.shift_norm _ t.base,←dist_eq_norm]
  exact w

end
end Voronoi.Bracket
