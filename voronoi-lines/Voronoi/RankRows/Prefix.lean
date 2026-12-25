import Voronoi.Strips.Choice
import Voronoi.NodeRings.Centers

/-!
# Order statistics with independently sorted columns
-/

namespace Voronoi.RankRows

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {U Z β : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {E W : Finset Z} {x y u v z : Z} {a : Bool} {V : Bool → Z → β}
variable {n m b h D j₀ k₀ : ℕ} {i j : Fin n} {l t : Fin (b+1)}
variable {K H G : ℝ} {w : Node f → ℕ} {O : Z → U} {X : Fin n → Z → Node f}

def early (g : Fin n → ℕ) (i : Fin n) :=
  (Iic i).image (Tuple.sort g)

theorem card_early (g : Fin n → ℕ) (i : Fin n) :
    (early g i).card = i.val+1 := by
  rw [early,card_image_of_injective _ (Tuple.sort g).injective,Fin.card_Iic]

theorem low (g : Fin n → ℕ) (m : i ∈ early g j) :
    g i ≤ g (Tuple.sort g j) := by
  obtain ⟨k,b,rfl⟩ := mem_image.mp m
  exact Tuple.monotone_sort g (mem_Iic.mp b)

theorem high (g : Fin n → ℕ) (m : i ∉ (Iio j).image (Tuple.sort g)) :
    g (Tuple.sort g j) ≤ g i := by
  obtain ⟨k,rfl⟩ := (Tuple.sort g).surjective i
  exact Tuple.monotone_sort g (le_of_not_gt (fun z =>
    m (mem_image_of_mem _ (mem_Iio.mpr z))))

theorem overlap (g g' : Fin n → ℕ) (h : i.val+D < j.val) :
    ∃ T : Finset (Fin n), D < T.card ∧
      ∀ p ∈ T, g (Tuple.sort g i) ≤ g p ∧ g' p ≤ g' (Tuple.sort g' j) := by
  let L := (Iio i).image (Tuple.sort g)
  refine ⟨early g' j \ L,?_,fun p b =>
    ⟨high g (mem_sdiff.mp b).2,low g' (mem_sdiff.mp b).1⟩⟩
  have v : L.card = i.val := by
    unfold L
    rw [card_image_of_injective _ (Tuple.sort g).injective,Fin.card_Iio]
  have z := le_card_sdiff L (early g' j)
  rw [card_early,v] at z
  omega

end
end Voronoi.RankRows
