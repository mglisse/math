import Voronoi.PathLists.Cells

/-!
# A budget proportional to the number of requested pairs
-/

namespace Voronoi.PathLists

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches CellLists Timeline
open scoped Classical
noncomputable section

variable {E α ι κ ν : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable {I J : Finset ι} {e : ι → α × α} {p q r : ι → Node f} {t : ι → ν}
variable {w w' : Node f → ℕ} {u : κ → Node f} {v : ν → κ}
variable {B : α × α → Finset ν} {ρ : α × α → ν → κ} {a : α × α → ν → Node f}
variable {H : α × α → Node f → Node f → Prop}
variable {b n C D K L h m N F : ℕ} {R : ℝ}

open FourthGrid (fee)

theorem pairs (I : Finset ι) (e : ι → α × α) (k : ι → κ) :
    (I.image e).card ≤ Tickets.units I e k :=
  Tickets.Knows.card (fun _ _ _ _ h => congrArg Prod.fst h)

theorem mem_cells {l : α × α} {i : ν} (m : i ∈ B l) : ρ l i ∈ cells B ρ l :=
  mem_image_of_mem _ m

theorem Gaps.budget [Fintype α] [LinearOrder ν] [Nonempty ν]
    [Fintype κ] [LinearOrder κ] [Nonempty κ]
    (g : Gaps w u v ρ a (entries I e t) H)
    (tr : Traversal w) (ord : StrictMono (w ∘ u)) (mono : Monotone v)
    (card : Fintype.card κ ≤ 2^h) (size : Fintype.card α ≤ 2^h) (o : 1 ≤ R)
    (pack : Packing (E × ℝ) (64*(8*1+2)^4) D)
    (pk : Packing (E × ℝ) (64*(8*(1*R)+2)^4) m) (pb : 0 < b)
    (test : PathGrid.PathTest H h (D*2) b C R) :
    Rounding.Budget (entries I e t)
      ((2*fee D m b h)*Tickets.units I e (fun _ => ())) (2*(fee D m b h*C)) := by
  obtain ⟨y,d⟩ := g.located tr
  have x := FourthGrid.budget (Node.ranks tr) (fun _ => mem_univ _) ord size card
    (fun _ a => support a) o (Node.packing pack) (Node.packing pk) pb (test _ u _ y card d)
  have f := PathEvents.budget x mono ρ (g.inside tr ord)
    (fun _ _ m => mem_cells m)
  intro A P u s
  rw [mul_assoc]
  exact (f u s).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pairs ..))) _)

end
end Voronoi.PathLists
