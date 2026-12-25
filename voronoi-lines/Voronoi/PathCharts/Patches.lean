import Voronoi.PathCharts.Constants

/-!
# The single exponential bound for patches
-/

namespace Voronoi.PathCharts

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {p : LongStars.Setup d (1/20) R η}
variable {Φ : DiameterRows.Scheme d}

theorem patches (d : ℕ) :
    ∃ B, 0 < B ∧ ∀ K : ℝ, 1 ≤ K →
      ∃ η, 0 < η ∧ 1000000000*(factor K)^2*η ≤ 1 ∧
        Guard.Bound (χ:=some d) (Patches K η B) (Rate .height 1) := by
  obtain ⟨B,A,H,R,D,g⟩ := PinnedRadii.boost (by norm_num : (0:ℝ) < 1/20)
    (by norm_num) (by norm_num : (1:ℝ) ≤ 1000000)
  refine ⟨B,g.pb,?_⟩
  intro K pk
  obtain ⟨η,b,u⟩ := constants pk g.pb
  exact ⟨η,b.pe,u,narrow d g b⟩

end
end Voronoi.PathCharts
