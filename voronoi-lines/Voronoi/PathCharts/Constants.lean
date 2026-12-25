import Voronoi.PathCharts.Narrow

/-!
# Choosing the threshold on the short chord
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

theorem constants (pk : 1 ≤ K) (pb : 0 < B) :
    ∃ η, Soft.Parameters K B η ∧ 1000000000*(factor K)^2*η ≤ 1 := by
  have k := one_pos.trans_le pk
  have pf : 0 < factor K := one_pos.trans_le (factor_big pk)
  have ps : 0 < Soft.scale B := by unfold Soft.scale; positivity
  let η := min (min ((1/20)^2/10000) (1/(20000*Soft.scale B*K)))
    (min (1/(1000000000000*K)) (1/(1000000000*(factor K)^2)))
  have pe : 0 < η := by unfold η; positivity
  obtain ⟨⟨b,h⟩,z,q⟩ : (η ≤ (1/20)^2/10000 ∧ η ≤ 1/(20000*Soft.scale B*K)) ∧
      η ≤ 1/(1000000000000*K) ∧ η ≤ 1/(1000000000*(factor K)^2) := by
    simp only [← le_min_iff]; exact le_rfl
  have r : Soft.Parameters K B η := by
    refine ⟨pk,pb,pe,b,?_,?_⟩
    · exact (le_div_iff₀' (by positivity)).mp z
    linarith only [(le_div_iff₀' (by positivity : 0 < 20000*Soft.scale B*K)).mp h]
  exact ⟨η,r,(le_div_iff₀' (by positivity)).mp q⟩

end
end Voronoi.PathCharts
