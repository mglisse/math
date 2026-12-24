import Voronoi.Spots.Sorted
import Voronoi.Ranges.Logs

/-!
# Point lists to any fixed precision at every fixed logarithmic depth
-/

namespace Voronoi

open Finset Exponent Exponent.Count Nearest Budget Spots

/-- For each supported pair one may store points sampled from the
contacts of triples using that pair. For every triple using it, at
least one stored point lies within ε times its contact diameter of
some contact. The total storage is at most the number of supported
pairs times any fixed iterated logarithm, up to a constant. -/
theorem line_voronoi_point_lists (r : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
      ∀ L : α → Site R3, Skew L → ∀ (M : Finset (Finset α)) (X : Finset α → R3),
        (∀ i ∈ M, i.card = 3 ∧ Exact L i (X i)) →
          ∃ H, (H.card : ℝ) ≤ C * (support M).card * lineLog r (Fintype.card α) ∧
            Serves L M X ε H := by
  obtain ⟨u,v,t⟩ := lists none (r+1) (show 0 < ε/2 by positivity)
  obtain ⟨C,c,q⟩ := Ranges.absorb ((Agreement.Bound.const (27*256)).mul v)
  refine ⟨C,by positivity,?_⟩
  intro α _ _ p L sk M X w
  obtain ⟨H,d,g⟩ := sorted (u:=u) p sk t w pos
  refine ⟨H,?_,g⟩
  calc
    _ ≤ (C:ℝ) * (support M).card * Agreement.steps r (Fintype.card α) := by
      exact_mod_cast (d.trans (Nat.mul_le_mul_left _ (q _ p))).trans_eq (by ring :
        (support M).card * (C * Agreement.steps r (Fintype.card α)) =
          C * (support M).card * Agreement.steps r (Fintype.card α))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Ranges.real_bound r p) (by positivity)

end Voronoi
