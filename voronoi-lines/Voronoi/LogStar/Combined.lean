import Voronoi.LogStar.Samples

/-!
# All positions, including memberships and closure incidences
-/

namespace Voronoi.LogStar

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {r n j h k d : ℕ} {f g : ℕ → ℕ}
open Arbitrary Repetition Towers Tier

theorem combined :
    ∃ C : ℕ, ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        L.card^2 * 2^2^2^(C*(logStar L.card+1)) := by
  obtain ⟨K,_,h⟩ := Shadow.transfer
  obtain ⟨d,b,t⟩ := tested
  obtain ⟨C,y⟩ := ((Rate.const K).mul ((b.add (.const 1)).pow 2)).relax.triple
  refine ⟨C,?_⟩
  intro L l m
  obtain ⟨x,v,z,w⟩ := h L l m _ (t L.card)
  exact ⟨x,v,z,w.trans ((Nat.mul_le_mul_right _ (y L.card)).trans_eq (mul_comm ..))⟩

end
end Voronoi.LogStar
