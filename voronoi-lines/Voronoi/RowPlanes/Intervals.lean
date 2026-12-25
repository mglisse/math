import Voronoi.RowScales.Skip

/-!
# The interval packing and piercing alternatives
-/

namespace Voronoi.RowPlanes

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial RowScales
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

theorem intervals {ι : Type} (L H : ι → ℝ)
    (T : Finset ι) (cap : n * b ≤ T.card) :
    (∃ t : Fin n → ι, (∀ j, t j ∈ T) ∧ ∀ ⦃i j⦄, i < j → H (t i) < L (t j)) ∨
    (∃ z, b ≤ (T.filter fun i => z ∈ Set.Icc (L i) (H i)).card) := by
  induction n generalizing T with
  | zero =>
    exact .inl ⟨Fin.elim0,fun j => j.elim0,fun i => i.elim0⟩
  | succ n ih =>
    by_cases small : b = 0
    · exact .inr ⟨0,by omega⟩
    rw [Nat.succ_mul] at cap
    obtain ⟨i,m,v⟩ := exists_min_image T H (card_pos.mp (by omega))
    let P (j) := H i < L j
    by_cases enough : n * b ≤ (T.filter P).card
    · obtain ⟨t,h,g⟩|⟨z,l⟩ := ih _ enough
      · left
        refine ⟨Fin.cons i t,?_,?_⟩
        · intro j
          cases j using Fin.cases with
          | zero => exact m
          | succ j => exact (mem_filter.mp (h j)).1
        intro j k e
        cases k using Fin.cases with
        | zero => exact False.elim ((Fin.zero_le _).not_gt e)
        | succ k =>
          cases j using Fin.cases with
          | zero => exact (mem_filter.mp (h k)).2
          | succ j => exact g (Fin.succ_lt_succ_iff.mp e)
      exact .inr ⟨z,l.trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))⟩
    right
    refine ⟨H i,le_trans (b:=(T.filter fun j => ¬P j).card) ?_ (card_le_card ?_)⟩
    · have e := card_filter_add_card_filter_not (s:=T) P
      omega
    intro j e
    obtain ⟨u,v'⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨u,le_of_not_gt v',v _ u⟩

end
end Voronoi.RowPlanes
