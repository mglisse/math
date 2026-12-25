import Voronoi.WalkLabels.Tests

/-!
# The two endpoint readings on the final subgraph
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

theorem readings (d : Test V E S P Z A c k M) (u : Exact E c p t)
    (rich : Plentiful V 4 M A) (b : Supported V S T (rev P)) (h : Supported V S T P)
    (r₀ : Reserve V T U P) :
    Readings V U P (view E k A p t Z) (LongGaps.rises (α × α) A) k := by
  refine ⟨fun _ _ _ _ _ eq => same_vertex d eq,?_⟩
  intro e f a n w l
  have s := r₀.sub.trans h.1
  exact before (compare_at d u rich b h r₀ w l) (self_mem d (s w.left) a)
    (self_mem d (s w.right) a) (center_mem d (w.mono s) l)

end
end Voronoi.WalkLabels
