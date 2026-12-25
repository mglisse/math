import Voronoi.WalkLabels.Form

/-!
# The affine gap and all of its sampling heights belong to the vertex
-/

namespace Voronoi.WalkLabels

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks WalkCharts Slopes
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {c : α × α → α × α → ℕ}
variable {p : α × α → Slopes.Form} {t : α × α → ℝ}

def view (E : Finset (α × α)) (k : ℕ) (A : Palette 4) (p : α × α → Form)
    (t : α × α → ℝ) (Z : Bool → ℕ → α × α → α × α) (a : Bool) (e : α × α) : View :=
  ⟨line A p Z a e,t (center Z a e),(samples E k Z a e).image t⟩

theorem same_vertex (d : Test V E S P Z A c k M) (eq : V a e = V a f) :
    view E k A p t Z a e = view E k A p t Z a f := by
  have b := LongGaps.index_lt (α × α) A a le_rfl
  have x : center Z a e = center Z a f := d.selected.vertex eq 0 (by decide)
  have y : line A p Z a e = line A p Z a f := by
    unfold line
    dsimp only
    rw [d.selected.vertex eq (LongGaps.index (α × α) A a + 1) (by omega),
      d.selected.vertex eq (LongGaps.index (α × α) A a) (by omega)]
  unfold view samples
  rw [y,x]

theorem center_mem (d : Test V E S P Z A c k M)
    (w : Face V S P n a e f) (l : n ≤ k) :
    (view E k A p t Z a e).center ∈ (view E k A p t Z a f).samples ∧
    (view E k A p t Z a f).center ∈ (view E k A p t Z a e).samples := by
  obtain ⟨v,u⟩ := shared d.split d.selected w l
  exact ⟨mem_image_of_mem t v,mem_image_of_mem t u⟩

end
end Voronoi.WalkLabels
