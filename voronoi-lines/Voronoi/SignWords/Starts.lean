import Voronoi.ThomCuts.Comparison
import Voronoi.OrderedLayers.Crossing

/-!
# Initial segments of observations at arbitrary real heights
-/

namespace Voronoi.SignWords

open Finset ThomCuts
open scoped Classical
noncomputable section

variable {ι : Type} {W U J : Finset ι} {C : Finset ℝ} {a : ℝ} {H : ι → ℝ}
variable {i j : ι} {m b n : ℕ} {P : ι → Prop}

def starts (W : Finset ι) (H : ι → ℝ) :=
  insert ∅ (W.image fun i => W.filter (fun j => H j ≤ H i))

theorem starts_size (W : Finset ι) (H : ι → ℝ) :
    (starts W H).card ≤ W.card+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)

theorem initial (u : U ⊆ W)
    (d : ∀ i ∈ U, ∀ j ∈ W, H j ≤ H i → j ∈ U) : U ∈ starts W H := by
  rcases U.eq_empty_or_nonempty with z|w
  · exact mem_insert.mpr (.inl z)
  obtain ⟨i,m,l⟩ := exists_max_image U H w
  refine mem_insert_of_mem (mem_image.mpr ⟨i,u m,?_⟩)
  ext j
  exact mem_filter.trans ⟨fun h => d _ m _ h.1 h.2,fun h => ⟨u h,l _ h⟩⟩

def below (W : Finset ι) (H : ι → ℝ) (a : ℝ) := W.filter (fun j => H j < a)
def upto (W : Finset ι) (H : ι → ℝ) (a : ℝ) := W.filter (fun j => H j ≤ a)

theorem below_mem (W : Finset ι) (H : ι → ℝ) (a : ℝ) : below W H a ∈ starts W H :=
  initial (filter_subset ..) fun _ x _ s l => mem_filter.mpr ⟨s,l.trans_lt (mem_filter.mp x).2⟩

theorem upto_mem (W : Finset ι) (H : ι → ℝ) (a : ℝ) : upto W H a ∈ starts W H :=
  initial (filter_subset ..) fun _ x _ s l => mem_filter.mpr ⟨s,l.trans (mem_filter.mp x).2⟩

end
end Voronoi.SignWords
