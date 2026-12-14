import Voronoi.Exponent.SideRule

/-!
# The geometric upper bound for exact nearest sets

The input here is uniform real-algebraic decomposition for five fixed
families of formulas. The marked sets, trees, forbidden graphs, all
witnesses and all geometric tests are supplied by the proof.
-/

namespace Voronoi.Exponent

open Nearest Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Uniformity (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop where
  components : ∀ q : ℕ, 0 < q → ∃ N, LiftedSlice.Uniform E q N
  angular : ∀ q : ℕ, 0 < q → Nonempty (Angular.Decomposition E q)
  mixed : ∀ q : ℕ, 0 < q → ∃ m D, Mixed.Cuts E q m D
  high : ∀ q : ℕ, 0 < q → ∃ m D, Tall.Cuts E q m D
  annular : ∀ q : ℕ, 0 < q → ∃ D, AnnularCuts E q D

theorem Uniformity.tests [ProperSpace E] (h : Uniformity E) (seed : Frame E) : Tests E := by
  refine tests_of_side seed h.components h.angular h.mixed h.high h.annular ?_
  intro q pos
  obtain ⟨D,c⟩ := h.annular q pos
  exact NearFoot.side seed c

abbrev R3 := EuclideanSpace ℝ (Fin 3)

theorem Uniformity.exact_sets (h : Uniformity R3) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ((realized L k).card:ℝ) ≤ D*(Fintype.card α:ℝ)^((2:ℝ)+ε) :=
  realized_size (h.tests Frame.euclidean) pos

end Voronoi.Exponent
