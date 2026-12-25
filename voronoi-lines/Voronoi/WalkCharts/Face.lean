import Voronoi.WalkCharts.Stars

/-!
# Uniform separation at every height used by either endpoint
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

variable {c : α × α → α × α → ℕ}

def gap (A : Palette 4) (c : α × α → ℕ) (Z : Bool → ℕ → α × α → α × α)
    (a : Bool) (e : α × α) :=
  span (record c Z) a (LongGaps.index (α × α) A a) e

theorem Test.positive (d : Test V E S P Z A c k M) (l : z ∈ E)
    (u : e ∈ patch E z (reach k) S) (a : Bool) : 0 < gap A (c z) Z a e :=
  Nat.sub_pos_of_lt ((d.small l).grow u a _ (LongGaps.index_lt _ A a le_rfl))

theorem Test.face (d : Test V E S P Z A c k M) (rich : Plentiful V 4 M A)
    (b : Supported V S T (rev P)) (t : Supported V S T P) (r : Reserve V T U P)
    (w : Face V U P n a e f) (l : n ≤ k)
    (v : z ∈ samples E k Z a e ∨ z ∈ samples E k Z a f) :
    0 < gap A (c z) Z a e ∧ 0 < gap A (c z) Z a f ∧
    (if LongGaps.rises (α × α) A then 4*gap A (c z) Z a e < gap A (c z) Z a f
    else 4*gap A (c z) Z a f < gap A (c z) Z a e) := by
  have st := inside d.selected
  have h := r.sub.trans t.1
  have s := localize (h.trans st) d.split w l
    (v.imp (close d.split d.selected (h w.left)) (close d.split d.selected (h w.right)))
  have j := (mem.mp s.left).2.root
  have q : patch E z (core k) U ⊆ patch E z (reach k) S := mono h (Nat.le_add_right ..)
  exact ⟨d.positive j (q s.left) a,d.positive j (q s.right) a,
    LongGaps.separated rich le_rfl (d.along j) (extra d.split (t.1.trans st) r)
      (support d.split st b) (support d.split st t) (d.colors z j) s l⟩

end
end Voronoi.WalkCharts
