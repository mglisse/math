import Voronoi.TransverseRows.Narrow

/-!
# One transverse pair at each mark
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

theorem samples (χ : Option ℕ) (pa : 0 < A) :
    Guard.Bound (χ:=χ) (Nearby.Turning A) (Rate .height 1) := by
  cases χ with
  | none =>
    obtain ⟨f,v,c⟩ := exposed 0 pa
    exact ⟨f,v,fun S h => c (ContactOrder.recorded S) h⟩
  | some d => exact exposed d pa

theorem retained (pt : 0 < τ) {α : Type} [Fintype α] [LinearOrder α]
    (a : 1 ≤ Fintype.card α) {L : α → Site R3} (sk : Skew L)
    (pk : 1 ≤ k) (cap : k ≤ 2) {M : Finset (Finset α)} (g : Family L M k)
    (h : ∀ i ∈ M, ∃ x ∈ i, ∃ y ∈ i, |inner ℝ (L x).u (L y).u| ≤ 1-τ) :
    Short.retained (Nearby.Turning (4/τ)) a sk pk cap M := by
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk cap
  refine ⟨U,sub,many,s,?_⟩
  intro i hi
  obtain ⟨x,hx,y,hy,sep⟩ := h i (sub hi)
  exact ⟨x,hx,y,hy,Transverse.across pt (L x).unit (L y).unit sep⟩

end
end Voronoi.TransverseRows
