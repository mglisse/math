import Voronoi.Strips.Sort

/-!
# Separating the block maxima
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

theorem blocks (g : Fin m → ℕ) (cap : n * (h+1) ≤ m) :
    ∃ (B : Fin n → Finset (Fin m)) (p : Fin n → ℕ),
      Monotone p ∧ (∀ j, h < (B j).card) ∧
      (∀ j, ∀ i ∈ B j, g i ≤ p j) ∧
      ∀ j k, j < k → ∀ i ∈ B k, p j ≤ g i := by
  let L := Fin.last h
  refine ⟨fun j => univ.image (rank g cap j),fun j => g (rank g cap j L),?_,?_,?_,?_⟩
  · intro j k e
    rcases e.eq_or_lt with rfl|lt
    · exact le_rfl
    exact rank_mono g cap lt L L
  · intro j
    have e : Function.Injective (rank g cap j) :=
      (Tuple.sort g).injective.comp (across cap j).injective
    rw [card_image_of_injective _ e,card_univ,Fintype.card_fin]
    exact Nat.lt_succ_self h
  · intro j i m
    obtain ⟨l,_,rfl⟩ := mem_image.mp m
    exact Tuple.monotone_sort g ((across cap j).monotone (Fin.le_last l))
  intro j k e i m
  obtain ⟨l,_,rfl⟩ := mem_image.mp m
  exact rank_mono g cap e L l

end
end Voronoi.Strips
