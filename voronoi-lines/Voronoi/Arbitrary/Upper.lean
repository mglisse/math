import Voronoi.Arbitrary.Transfer

/-!
# Upper bound for all families of lines in Euclidean three-space
-/

namespace Voronoi.Exponent

open Nearest

/-- Count connected components separately for every exact nearest-label set.
There are no restrictions on the directions, intersections or multiplicities. -/
theorem upper {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), (features L).Finite ∧
      ((features L).ncard:ℝ) ≤ C*(Fintype.card α:ℝ)^((2:ℝ)+ε) := by
  obtain ⟨K,k,t⟩ := Arbitrary.transfer
  obtain ⟨C,c,g⟩ := Arbitrary.transfer_growth pos
  refine ⟨K*C,by positivity,?_⟩
  intro α _ h L
  obtain ⟨G,one,generic,r⟩ := g _ h
  obtain ⟨fin,b⟩ := t h G one generic L
  refine ⟨fin,?_⟩
  rw [mul_assoc]
  exact (Nat.cast_le.mpr b).trans (by rw [Nat.cast_mul]; gcongr)

end Voronoi.Exponent
