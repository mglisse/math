import Voronoi.Propagation.Run

/-!
# The invariant before and after a run
-/

namespace Voronoi.Propagation

open Finset SpatialTree Exponent Canopy Watch Relation
open scoped Classical
noncomputable section

variable {ι : Type} {i j k : ι} {g : Net R3} {p q : ι → R3} {u v : Site R3}
variable {s e d : ι → ℝ} {a b B T ε : ℝ} {r : ι → ι → Prop}

/-- A direct station test is available inside a possibly
different distance d at each destination. -/
structure Road (r : ι → ι → Prop) (g : Net R3) (p q : ι → R3) (s d : ι → ℝ)
    (B T : ℝ) : Prop where
  positive : 0 < B
  target : |T| ≤ 10^4 * B
  step : ∀ ⦃i j⦄, r i j → ∃ b, Link g p q i j b ∧ 10^21 * b ≤ d j
  member : ∀ i, p i ∈ g.S
  station : ∀ i j, |s i - s j| ≤ dist (q i) (q j)
  test : ∀ ⦃i j⦄, r i j → B + |s j| ≤ d j → s j ≤ T

/-- The last good observation and the final run of small changes. -/
def Held (g : Net R3) (p q : ι → R3) (s : ι → ℝ) (B T : ℝ) (j : ι) :=
  ∃ k, s k ≤ T ∧ (k = j ∨ Link g p q k j (B/10^12))

namespace Road
variable (h : Road r g p q s d B T)
include h

theorem weak (m : Held g p q s B T j) : s j ≤ T + B/10^8 := by
  obtain ⟨k,w,rfl|l⟩ := m
  · exact w.trans (le_add_of_nonneg_right (by have := h.positive; positivity))
  have a := (h.station k j).trans (l.near (h.member k) (h.member j))
  linarith only [w,(abs_le.mp a).1,h.positive]

omit h in
theorem next_small (m : Held g p q s B T i) (l : Link g p q i j b)
    (a : b ≤ B/10^12) : Held g p q s B T j := by
  obtain ⟨k,w,rfl|z⟩ := m
  · exact ⟨_,w,.inr (l.grow a)⟩
  exact ⟨_,w,.inr (z.trans (l.grow a))⟩

end Road

end
end Voronoi.Propagation
