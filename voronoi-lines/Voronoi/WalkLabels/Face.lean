import Voronoi.WalkLabels.View

/-!
# The gap comparison holds on the union of the two sets of observations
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

def Compare (b : Bool) (x y : View) := ∀ j ∈ x.samples ∪ y.samples,
  0 < value x.gap j ∧ 0 < value y.gap j ∧
  (if b then 4*value x.gap j < value y.gap j else 4*value y.gap j < value x.gap j)

theorem compare_at (d : Test V E S P Z A c k M) (u : Exact E c p t)
    (rich : Plentiful V 4 M A) (b : Supported V S T (rev P)) (h : Supported V S T P)
    (r₀ : Reserve V T U P)
    (w : Face V U P n a e f) (l : n ≤ k) :
    Compare (LongGaps.rises (α × α) A) (view E k A p t Z a e) (view E k A p t Z a f) := by
  intro j q
  change j ∈ (samples E k Z a e).image t ∪ (samples E k Z a f).image t at q
  rw [← image_union] at q
  obtain ⟨z,m,rfl⟩ := mem_image.mp q
  have v := mem_union.mp m
  have z' : z ∈ E := v.elim (fun t => (mem_near.mp t).last) (fun t => (mem_near.mp t).last)
  obtain ⟨i,o,y⟩ := d.face rich b h r₀ w l v
  simp only [view,at_height d z' u (h.1 (r₀.sub w.left)) a i,
    at_height d z' u (h.1 (r₀.sub w.right)) a o]
  refine ⟨by exact_mod_cast i,by exact_mod_cast o,?_⟩
  split at y
  next b' => rw [if_pos b']; exact_mod_cast y
  next b' => rw [if_neg b']; exact_mod_cast y

end
end Voronoi.WalkLabels
