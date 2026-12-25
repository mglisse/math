import Voronoi.WalkCharts.Arms

/-!
# Heights sampled at the first reserved edge of each vertex
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

/-- Use the same center for every edge at a given endpoint. -/
def center (Z : Bool → ℕ → α × α → α × α) (a : Bool) (e : α × α) := Z a 1 e

def samples (E : Finset (α × α)) (k : ℕ) (Z : Bool → ℕ → α × α → α × α)
    (a : Bool) (e : α × α) := near E (center Z a e) (2*k+3)

theorem one (w : Refines V) (p : Paths V S E P Z 9) (t : e ∈ S) (a : Bool) :
    Steps E e 1 (center Z a e) := through Subset.rfl w (p.run t a 1 (by decide))

theorem own (k : ℕ) (w : Refines V) (p : Paths V S E P Z 9) (t : e ∈ S) (a : Bool) :
    center Z a e ∈ samples E k Z a e := OffsetWalks.same (one w p t a).last

theorem shared (w : Refines V) (p : Paths V S E P Z 9)
    (q : Face V S P n a e f) (l : n ≤ k) :
    center Z a e ∈ samples E k Z a f ∧ center Z a f ∈ samples E k Z a e := by
  have t := ((one w p q.left a).flip.join (ends_close (inside p) w q)).join (one w p q.right a)
  exact ⟨mem_near.mpr (t.flip.long (by omega)),mem_near.mpr (t.long (by omega))⟩

theorem close (w : Refines V) (p : Paths V S E P Z 9)
    (t : e ∈ S) (m : z ∈ samples E k Z a e) : Steps E z (2*k+4) e :=
  (mem_near.mp m).flip.join (one w p t a).flip

end
end Voronoi.WalkCharts
