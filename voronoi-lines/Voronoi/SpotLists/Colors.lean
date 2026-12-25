import Voronoi.SpotGrid.Price
import Voronoi.SpotMoves.Test
import Voronoi.CellLists.Cost
import Voronoi.Spots.Obtain

/-!
# Retaining the grid and rank when constructing contact intervals
-/

namespace Voronoi.SpotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors Orders.Space Spots Tickets CellLists
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}

theorem colored {E ν : Type} [MetricSpace E] [Nonempty E] {S : Finset E}
    {f : Anchors.Grid S} {V : ν → Finset E} {T : Finset ν} (small : s < 4)
    (pack : Spatial.Packing E (200*(4*16^4)+2) F) (large : 512 ≤ 16^4 * ε)
    (full : ∀ i ∈ T, (V i).Nonempty) (sub : ∀ i ∈ T, V i ⊆ S)
    (chosen : ∀ i ∈ T, Chosen f 4 s n (V i)) :
    ∃ l : Layout S T V ε F, Compatible (parts f small (marked f 4 s n)) 0 l.rank := by
  obtain ⟨w,h⟩ := (parts f small (marked f 4 s n)).ranks
  choose! x mx l using fun i m => exists_min_image (V i) w (full i m)
  choose! y my r using fun i m => exists_max_image (V i) w (full i m)
  refine ⟨⟨w,w ∘ x,w ∘ y,fun i m => l _ m _ (my _ m),
    fun i m => ⟨_,my i m,rfl⟩,fun i m _ p => ⟨l _ m _ p,r _ m _ p⟩,?_,?_⟩,h⟩
  · intro i a z p u v
    obtain ⟨t,q,j,g⟩ := selected small (sub i a) large (chosen i a)
    have e := (j _ (mx i a)).trans (j _ (my i a)).symm
    have d := h.between t (Nat.zero_le _) _ (sub i a (mx i a)) _ p _ (sub i a (my i a)) u v e
    exact g _ p (d.symm.trans (j _ (mx i a)))
  · intro a d A ord many
    refine select h ord (by norm_num) pack (by simpa using many)
      (add_pos_of_nonneg_of_pos (Spatial.nonneg _) one_pos) ?_
    exact (Spatial.monotone (biUnion_subset.mpr ord.inside)).trans (le_add_of_nonneg_right zero_le_one)

end
end Voronoi.SpotLists
