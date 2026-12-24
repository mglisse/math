import Voronoi.Easy.Triangle

/-!
# Preserving the particular center witnessing an easy face
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

theorem colored {b : Fin 4} (h : Tested L M X c)
    (u : G ⊆ good L M X) (v : G ⊆ faces M c b) :
    ∃ Y, Triangle L G Y c ∧ ∀ T ∈ G, Simple L T (Y T) := by
  have pick (T) (m : T ∈ G) : ∃ W ∈ M, T ⊆ W ∧ Simple L T (X W) :=
    (mem_filter.mp (u m)).2
  choose! w p i simple using pick
  have size (T) (m : T ∈ G) : T.card = 3 := by
    obtain ⟨_,_,_,s⟩ := mem_triples.mp (mem_filter.mp (v m)).1
    exact s
  refine ⟨X ∘ w,⟨size,?_,?_,?_,?_,?_⟩,simple⟩
  · exact fun _ a => (h.colors _ (p _ a)).mono (i _ a)
  · exact fun _ a j m => h.weak _ (p _ a) j (i _ a m)
  · exact fun _ a => (h.sep _ (p _ a)).mono (i _ a)
  · intro U u T z eq j x k y ne a₁ a₂
    have d := h.once _ (p _ u) _ (p _ z) eq j (i _ u x) k (i _ u y)
      ne (i _ z a₁) (i _ z a₂)
    rw [remove_color h (p _ u) (v u) (i _ u),remove_color h (p _ z) (v z) (i _ z),d]
  intro V
  obtain ⟨E,l,q⟩ := h.tests V
  refine ⟨E,l,?_⟩
  intro T m out j mj k mk ne a z colors
  convert q _ (p _ m) out _ (i _ m mj) _ (i _ m mk) ne a z colors using 1
  congr 2
  exact Subsingleton.elim _ _

theorem erased {b : Fin 4} (t : Triangle L G X c)
    (l : ∀ T ∈ G, b ∉ T.image c) (W) (m : W ∈ G) :
    W.image c = univ.erase b := by
  apply eq_of_subset_of_card_le
  · intro i mi
    exact mem_erase.mpr ⟨fun e => l W m (e ▸ mi),mem_univ _⟩
  rw [card_image_of_injOn (t.colors _ m),t.size _ m,card_erase_of_mem (mem_univ b)]
  simp

end
end Voronoi.Easy
