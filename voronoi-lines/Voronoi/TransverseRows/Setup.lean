import Voronoi.EscapeRows.Estimate
import Voronoi.EqualBoxes.Price
import Voronoi.WideRows.Count

/-!
# Uniform radius assumptions for a local test
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

/-- The extra threshold and band ratio can be chosen after the
parameters of the equal-box comparison. -/
structure Prepared (D₀ : DiameterRows.Scheme d) (H J : ℝ) (S : Sample R3 (some d)) :
    Prop extends EqualBoxes.Tall D₀ S where
  tall : ∀ i ∈ S.M, H*S.d i ≤ S.r i
  gap : Breadth.BandGap J S

theorem Prepared.cap (p : Prepared D₀ H J S) : Breadth.Common S 1 :=
  fun _ m _ b _ l _ u => (p.common _ m _ b _ l _ u).trans D₀.reset.size.tiny

theorem setup (D₀ : DiameterRows.Scheme d) (J : ℝ) :
    ∃ c ε η B, Breadth.Setup c ε η B ∧ c ≤ D₀.c ∧ J ≤ B := by
  let c := min D₀.c (1/1000)
  have pc := lt_min D₀.reset.size.pos (by norm_num : (0:ℝ) < 1/1000)
  have tiny : 1000*c ≤ 1 := by linarith only [show c ≤ 1/1000 from min_le_right _ _]
  obtain ⟨ε,η,B,g⟩ := Breadth.Setup.make pc tiny
  have v : Breadth.Setup c ε η (max B J) := by
    refine { g with band := g.band.trans ?_ }
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (mul_pos pc pc).le
  exact ⟨c,ε,η,max B J,v,min_le_left ..,le_max_right ..⟩

end
end Voronoi.TransverseRows
