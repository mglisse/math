import Voronoi.StationRules.Ready

/-!
# Passing to normal caps
-/

namespace Voronoi.StationRules

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

open Travel.Rules

theorem frames (p : Setup c ε η R)
    (bound : Guard.Bound (χ:=some d) (Framed R₀ c R) (Rate .height 1)) :
    Guard.Bound (χ:=some d) (Directed R₀ c) (Rate .height 1) := by
  obtain ⟨K,r⟩ := normal_cost (χ:=some d) p
  obtain ⟨f,s,h⟩ := bound
  refine ⟨_,(Rate.const K).mul s,r (f:=f) h ?_ ?_⟩
  · rintro S ⟨a,t,m,_⟩ i mi
    linarith only [m.toMeasurements.short mi,
      mul_le_mul_of_nonneg_right (m.small _ mi) (S.positive_r _ mi).le,
      mul_pos (m.pa _ mi) (S.positive_r _ mi)]
  rintro S ⟨a,t,m,d,v,U,close⟩ I sub cap bands
  exact ⟨a,t,⟨m.toMeasurements.sub sub,fun _ h => m.small _ (sub h),
    fun _ h _ x _ j => d _ (sub h) _ x _ (sub j),fun _ h => v _ (sub h),cap,bands⟩,
    m.test.sub sub,U,close.unit,fun _ m => close.near _ (sub m)⟩

end
end Voronoi.StationRules
