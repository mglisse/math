import Voronoi.RadiusBand.Radius

/-!
# Exact minimizing sets of size three or four
-/

namespace Voronoi.RadiusBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R : ℝ}

/-- The order on labels serves only to represent each unordered
pair once. A different witnessing center can be used for every set. -/
theorem per_pair :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ R : ℝ, 0 < R → ∀ M : Finset (Finset α),
      (∀ i ∈ M, i.card = k+2 ∧ ∃ X, Exact A i X ∧
        ∀ x ∈ i, ‖(A x).residual X‖ ∈ Set.Icc R (2*R)) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := radius
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap R r M t
  refine c n a l A sk k pk cap R r M ?_
  intro i h
  obtain ⟨size,X,m,b⟩ := t i h
  obtain ⟨u,d,q⟩ := Leads.mark (χ:=none) m
    (fun _ _ _ _ ne => sk.feet ne _) (by omega)
  obtain ⟨x,g⟩ := card_pos.mp (by omega : 0 < i.card)
  exact ⟨size,X,u,d,q,(q.radius _ g) ▸ b _ g⟩

end
end Voronoi.RadiusBand
