import Voronoi.Features.ComponentCount

/-!
# The upper bound for generic three-dimensional line diagrams

Nearest.features counts the connected components of the loci with
a specified exact set of nearest labels, including unbounded features.
Nearest.Generic requires pairwise skewness, at most four winners at
every point and full differential rank at four-way winning ties.
-/

namespace Voronoi.Exponent

open Nearest

/-- A fixed number of connected features per realized set suffices
in aggregate. The bound also includes the singleton and pair terms. -/
theorem feature_factor :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Generic L → (features L).Finite ∧
      (features L).ncard ≤
        (Fintype.card α ^ 2 + (realized L 1).card + (realized L 2).card)*K := by
  obtain ⟨m,pm,choose_tag⟩ := tie_tags 4
  refine ⟨16*m,by omega,?_⟩
  intro α _ n L g
  haveI : Nonempty α := Fintype.card_pos_iff.mp n
  obtain ⟨tag,t⟩ := choose_tag L
  obtain ⟨fin,c⟩ := count_features g tag t
  exact ⟨fin,c.trans (Nat.mul_le_mul_right _ (active_bound g))⟩

/-- This conversion has a uniform constant even as the exponent varies. -/
theorem powers_from_sets :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε D : ℝ}, 0 < ε →
    (∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
      ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        ((realized L k).card:ℝ) ≤ D*(Fintype.card α:ℝ)^((2:ℝ)+ε)) →
    ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Generic L → (features L).Finite ∧
      ((features L).ncard:ℝ) ≤ (1+D+D)*K*(Fintype.card α:ℝ)^((2:ℝ)+ε) := by
  obtain ⟨K,pk,count⟩ := feature_factor
  refine ⟨K,by positivity,?_⟩
  intro ε D pos h α _ n L g
  obtain ⟨fin,a⟩ := count n L g
  refine ⟨fin,?_⟩
  have b : (Fintype.card α : ℝ)^2 ≤ (Fintype.card α : ℝ)^((2:ℝ)+ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n) (by linarith)
  have both := add_le_add (add_le_add b (h n L g.skew 1 le_rfl (by decide)))
    (h n L g.skew 2 (by decide) le_rfl)
  calc
    _ ≤ _ := (Nat.cast_le (α:=ℝ)).mpr a
    _ ≤ _ := by
      push_cast
      exact (mul_le_mul_of_nonneg_right both (show 0 ≤ (K:ℝ) by positivity)).trans_eq
        (by ring)

theorem generic_upper {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Generic L → (features L).Finite ∧
      ((features L).ncard:ℝ) ≤ C*(Fintype.card α:ℝ)^((2:ℝ)+ε) := by
  obtain ⟨D,p,h⟩ := exact_sets pos
  obtain ⟨K,k,t⟩ := powers_from_sets
  exact ⟨(1+D+D)*K,by positivity,fun {_} [_] => t pos (D:=D) h⟩

end Voronoi.Exponent
