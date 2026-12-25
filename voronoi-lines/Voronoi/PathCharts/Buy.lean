import Voronoi.PathCharts.Groups

/-!
# Counting patches after fixing the directions of their short chords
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

theorem price (s : LongStars.Settings p B A H D ξ) (b : Soft.Parameters K B η) :
    Guard.Bound (χ:=some d) (Framed K η B ξ) (Rate .height 1) := by
  apply PathScales.fields (K:=1000000000000*K) (H:=p.gap)
    (Clusters.cost_big (factor_big b.pk)) s.boost.pk (sub d K η B ξ)
  intro L
  refine ⟨_,_,Rate.const p.rows,Rate.const (p.cost L),?_⟩
  rintro h S ⟨D₀,a,t,x,g⟩ γ name keys
  refine ⟨fun u v => D₀ u ∧ D₀ v,x.placed b,?_,s.bound_pairs (P₀:=fun e => ¬(D₀ e.1 ∧ D₀ e.2)) g keys ?_ h L⟩
  · intro β inst π₀ name R m n steps enough
    exact Opposite.short_test x.setup steps (fun _ _ _ e => x.inner b e) enough
  exact fun _ _ _ e => x.outer b s.boost.toRoom e

end
end Voronoi.PathCharts
