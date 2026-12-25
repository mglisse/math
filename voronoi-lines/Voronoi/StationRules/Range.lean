import Voronoi.StationRules.Cap

/-!
# Allowing any fixed minimum pressure to diameter ratio
-/

namespace Voronoi.StationRules

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

theorem enough (d : ℕ) (p : 0 < M) (h : 0 < ξ) :
    ∃ P : Angles (some d), M ≤ Width.cut (P.atQ 0) ∧ (P.atQ 0).δ ≤ ξ := by
  obtain ⟨P⟩ := Exposure.orientations (some d)
  let z := min P.δ (min ξ (1/M))
  have a : 0 < z := lt_min P.pos (lt_min h (by positivity))
  let Q := shrink P a (show z ≤ P.δ from min_le_left ..)
  have l : (Q.atQ 0).δ ≤ min ξ (1/M) := min_le_right ..
  obtain ⟨u,v⟩ := le_min_iff.mp l
  refine ⟨Q,?_,u⟩
  apply le_of_mul_le_mul_left _ (Q.atQ 0).pos
  unfold Width.cut
  linarith only [(le_div_iff₀ p).mp v,(Q.atQ 0).enough]

end
end Voronoi.StationRules
