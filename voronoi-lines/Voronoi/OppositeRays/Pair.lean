import Voronoi.OppositeRays.Errors

/-!
# An earlier observation need only share one endpoint
-/

namespace Voronoi.OppositeRays

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth TransverseCap
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {W F' G : R3}

/-- From the old contact on x, the two new contacts travel
outwards in nearly opposite directions. -/
structure Sight (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label)
    (U : R3) (t s ε : ℝ) : Prop where
  old : i ∈ S.M
  shared : x ∈ i
  new : j ∈ S.M
  left : x ∈ j
  right : y ∈ j
  unit : ‖U‖ = 1
  first : Approx U (S.Q j x-S.Q i x) t ε
  last : Approx (-U) (S.Q j y-S.Q i x) s ε

namespace Sight

variable (p : Sight S i j x y U t s ε)
include p

theorem axis : ‖-U‖ = 1 := (norm_neg _).trans p.unit

omit p in
theorem orth :
    inner ℝ (S.Q j x-S.Q i x) (normal S j x-normal S i x) = 0 := by
  rw [inner_sub_right,orth_foot,orth_foot,sub_zero]

theorem span (tiny : ε ≤ 1/10) :
    Approx (-U) (S.Q j y-S.Q j x) (t+s) ε ∧ t+s ≤ 2*‖S.Q j y-S.Q j x‖ := by
  have v := corner p.unit p.first p.last tiny
  rwa [sub_sub_sub_cancel_right] at v

end Sight

/-- Two optional estimates on the full diameter of the old mark.
These are used in the older comparison of radii, independently of
the angular and strip arguments. -/
structure Sweep (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label)
    (U : R3) (t s ε : ℝ) : Prop extends Sight S i j x y U t s ε where
  small : S.d i ≤ ε*t
  far : S.d i ≤ ε*s

namespace Sweep

variable (p : Sweep S i j x y U t s ε)
include p

theorem old_near (m : y ∈ i) : ‖S.Q i y-S.Q i x‖ ≤ ε*s := by
  rw [← dist_eq_norm]
  exact ((S.s.mark _ p.old).spread _ m _ p.shared).trans p.far

theorem along (m : y ∈ i) : Approx (-U) (S.Q j y-S.Q i y) s (2*ε) := by
  apply p.last.move
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  exact p.old_near m

end Sweep

end
end Voronoi.OppositeRays
