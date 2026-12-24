import Voronoi.Propagation.Station

/-!
# At a crossing the direct test becomes available again
-/

namespace Voronoi.Propagation

open Finset SpatialTree Exponent Canopy Watch Relation
open scoped Classical
noncomputable section

variable {ι : Type} {i j k : ι} {g : Net R3} {p q : ι → R3} {u v : Site R3}
variable {s e d : ι → ℝ} {a b B T ε : ℝ} {r : ι → ι → Prop}

namespace Road
variable (h : Road r g p q s d B T)
include h

theorem next_large (m : Held g p q s B T i) (w : r i j)
    (l : Link g p q i j b) (v : 10^21 * b ≤ d j) (a : B/10^12 < b) :
    s j ≤ T := by
  by_contra! p
  apply p.not_ge
  apply h.test w
  have t := abs_le.mp h.target
  have x := abs_le.mp ((h.station i j).trans (l.near (h.member i) (h.member j)))
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [p,t.1,t.2,x.1,h.weak m,a,v,h.positive]

theorem next (w : r i j) (m : Held g p q s B T i) :
    Held g p q s B T j := by
  obtain ⟨b,l,v⟩ := h.step w
  rcases le_or_gt b (B/10^12) with a|a
  · exact next_small m l a
  exact ⟨j,h.next_large m w l v a,.inl rfl⟩

theorem follow (w : ReflTransGen r i j) (m : s i ≤ T) : s j ≤ T+B/10^8 := by
  apply h.weak
  induction w with
  | refl => exact ⟨_,m,.inl rfl⟩
  | tail _ a ih => exact h.next a ih

end Road

end
end Voronoi.Propagation
