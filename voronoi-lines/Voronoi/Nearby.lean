import Voronoi.Nearby.Positions
import Voronoi.Short.Marks
import Voronoi.AngularScale.Angles
import Voronoi.LinearSlice.Motion

/-!
# Exact triples and quartets with one transverse pair
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {α : Type} {τ ε : ℝ}

/-- No lower bound is required on the distances between contacts.
The transverse pair may change from mark to mark. -/
theorem one_pair (pt : 0 < τ) (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α), Family L A k →
      (∀ i ∈ A, ∃ x ∈ i, ∃ y ∈ i, |inner ℝ (L x).u (L y).u| ≤ 1-τ) →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ))^((1:ℝ)+ε) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨C,c,t⟩ := (count V P (by positivity : 0 < 4/τ)).support_power pos
  refine ⟨C,c,?_⟩
  intro α _ _ n L sk k pk cap A g h
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk cap
  suffices w : retained (Turning (4/τ)) n sk pk cap A by
    simpa only [Nat.cast_one] using t n sk pk cap A w
  refine ⟨U,sub,many,s,?_⟩
  intro i hi
  obtain ⟨x,hx,y,hy,sep⟩ := h i (sub hi)
  exact ⟨x,hx,y,hy,across pt (L x).unit (L y).unit sep⟩

end
end Voronoi.Nearby
