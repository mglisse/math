import Voronoi.PlotLists.Long

/-!
# The initial lists in both traversals of the tree
-/

namespace Voronoi.PlotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}

structure Initial (s : Scene f) (w w' : s.Cell → ℕ) (N : ℕ) : Prop where
  wide : ∀ b, CellLists.Provides S.M s.first s.bottom (f.R.pair b) w w' N
  fine : CellLists.Provides S.M s.fine s.bottom f.R.short w w' N

theorem Initial.sub (a : Initial s w w' N) {I : Finset (Finset S.label)} (i : I ⊆ S.M) :
    Initial (s.sub i) w w' N :=
  ⟨fun b => (a.wide b).sub i,a.fine.sub i⟩

def Offer (p : Plot.Parameters (some d)) (F h N : ℕ) :=
  ∀ {S : Sample R3 (some d)} {f : Model S p} (s : Scene f) {w w' : s.Cell → ℕ},
    levels S.n = h → Branches.Tree s.Cell F → Branches.Walks w w' → Initial s w w' N

theorem offer (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) (F : ℕ) :
    Needle.Uniform (Offer p F) (Rate .height 1) := by
  obtain ⟨x,rx,ax⟩ := TrailCost.available cfg F 2
  obtain ⟨y,ry,ay⟩ := TrailCost.available cfg F (2*68719476736)
  refine ⟨_,rx.add ry,?_⟩
  rintro h N low S f s w w' rfl tree ord
  have a₀ := (Nat.le_add_right ..).trans low
  have b₀ := (Nat.le_add_left ..).trans low
  constructor
  · intro l
    cases l with
    | none =>
      exact short ax pc (Climb.high s) (fun _ m => (s.chain m).2.2.2.1) tree ord a₀
    | some e => exact long ay pc s e tree ord b₀
  exact short ax pc (Climb.low s) (fun _ _ => le_rfl) tree ord a₀

end
end Voronoi.PlotLists
