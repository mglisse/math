import Voronoi.PlotLists.Short

/-!
# The two long pairs are observed at the diameter
-/

namespace Voronoi.PlotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}

theorem long_entry (s : Scene f) (m : i ∈ S.M) (e : Bool) :
    TwoScales.Entry S i (f.R.atEnd e i) (f.R.z i) 32
      (Tilted.scale S i (f.R.atEnd e i) (f.R.z i)) (s.middle i) := by
  have b := Climb.long f m e
  have no : ¬ Powers.ShortAt S i (f.R.atEnd e i) (f.R.z i) := b.span.not_gt
  rw [Tilted.scale,if_neg no]
  exact ⟨b.hit,Aspect.span m b.hit.left b.hit.right,fun _ l => s.mark m (b.hit.mem_of l)⟩

theorem long (a₀ : TrailCost.Available d F (2*68719476736) δ a) (pc : p.c ≤ δ)
    (s : Scene f) {w w' : s.Cell → ℕ} (e : Bool)
    (tree : Branches.Tree s.Cell F) (ord : Branches.Walks w w')
    (low : a (levels S.n) ≤ N) : CellLists.Provides S.M s.first s.bottom (f.R.long e) w w' N := by
  obtain ⟨B,h⟩ := Powers.prepare p.units f.group (Tilted.plan f.data.routes)
  refine a₀.get pc h (TrailRows.long_returns (r₁:=f.root) f.measured (by decide : 1 ≤ 68719476736))
    (fun _ m => (s.chain m).2.2.2.1) (Climb.high s).low ?_ tree ord low
  intro i m
  have z := Climb.long f m e
  refine ⟨z,long_entry s m e,?_⟩
  linarith only [(s.initial m z.hit.left).2.1,(s.first i).pos]

end
end Voronoi.PlotLists
