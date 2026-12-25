import Voronoi.PathGrid.Access

/-!
# A spatial version of the path count with locally ordered annuli
-/

namespace Voronoi.PathGrid

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches
open scoped Classical
noncomputable section

variable {E α ι κ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] [LinearOrder α] [Fintype ι]
variable {p q : ι → Node f} {g : ι → Finset α} {w : Node f → ℕ}
variable {F : α × α → Node f → Prop} {z : ι → Finset α → β}
variable {C D G K L M n m h k b t : ℕ} {R : ℝ}

def toll (D m t b C K h : ℕ) :=
  let r := FourthGrid.fee D m b (rank h)
  TreeBudget.toll r (r*C) (t*2) K

theorem paths {H : α × α → Node f → Node f → Prop} (low : ∀ i, p i ≤ q i) (s : Across g p q H)
    (len : ∀ i, (g i).card = n) (pn : 2 ≤ n) (cap : n ≤ 4)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (o : 1 ≤ R)
    (pack : Packing (E × ℝ) (64*(8*1+2)^4) D)
    (pk : Packing (E × ℝ) (64*(8*(1*R)+2)^4) m) (tree : Packing (E × ℝ) 32 t)
    (pb : 0 < b) (test : PathTest H (rank h) (D*2) b C R)
    (a : Inner g p q K) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll D m t b C K h := by
  rcases isEmpty_or_nonempty ι with i|i
  · simp
  obtain ⟨w,v,r⟩ := Node.walks f
  have x : 0 < FourthGrid.fee D m b (rank h) := Nat.add_pos_left (Nat.succ_pos 0) _
  exact TreeBudget.count (Node.tree tree) r low len pn cap x
    (available s size card o pack pk pb test r.left)
    (available s size card o pack pk pb test r.right) a

theorem count (low : ∀ i, p i ≤ q i) (s : Covers g p q F)
    (len : ∀ i, (g i).card = n) (pn : 2 ≤ n) (cap : n ≤ 4)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (o : 1 ≤ R)
    (pack : Packing (E × ℝ) (64*(8*1+2)^4) D)
    (pk : Packing (E × ℝ) (64*(8*(1*R)+2)^4) m) (tree : Packing (E × ℝ) 32 t)
    (pb : 0 < b) (test : Test F (rank h) (D*2) b C R)
    (a : Spans.Inside g z K) (l : Overlap g p q z L) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll D m t b C (L*K) h := by
  refine paths (H:=fun e _ => F e) low s len pn cap size card o pack pk tree pb ?_
    (inner (Node.tree tree) a l low)
  intro κ _ _ _ u A _ y d
  exact test _ u A y (fun e i r => d.data e i r)

end
end Voronoi.PathGrid
