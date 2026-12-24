import Voronoi.Plot.Scene

/-!
# Reading all marked cells in the selected tree
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y V : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
open SpatialTree
variable {s : Scene f} {j₀ j₁ : ℤ}

namespace Scene
variable (s : Scene f)

abbrev Cell := s.net.Cell
def W (i : Finset S.label) := f.coarse s.offset i
def U (i : Finset S.label) := f.far s.offset i

def cell (i : Finset S.label) (j : ℤ) := s.net.cell (f.pos i) j
def leaf (i : Finset S.label) := s.net.leaf (f.pos i)
def bottom (i : Finset S.label) := s.cell i (f.last i)
def fine (i : Finset S.label) := s.cell i (Model.lower (S:=S) i)
def middle (i : Finset S.label) := s.cell i (Model.diam (S:=S) i)
def first (i : Finset S.label) := s.cell i (f.start i)
def coarse (i : Finset S.label) := s.cell i (s.W i)
def far (i : Finset S.label) := s.cell i (s.U i)
def narrow (i : Finset S.label) := s.cell i (f.narrow i)
def wide (i : Finset S.label) := s.cell i (f.wide i)

theorem member (m : i ∈ S.M) : f.pos i ∈ s.net.S := s.cells.mem _ m
theorem center (m : i ∈ S.M) : (s.leaf i).center = f.pos i := s.net.center (s.member m)
theorem contains (i : Finset S.label) (j : ℤ) : s.cell i j ≤ s.leaf i := s.net.contains .. 
theorem nested (i : Finset S.label) (u : j₀ ≤ j₁) : s.cell i j₁ ≤ s.cell i j₀ :=
  s.net.nested _ u

theorem order (m : i ∈ S.M) :
    f.last i < Model.lower (S:=S) i ∧ Model.lower (S:=S) i < Model.diam (S:=S) i ∧
    Model.diam (S:=S) i ≤ f.start i ∧ f.start i < s.W i ∧
    s.W i < s.U i ∧ s.U i < f.narrow i ∧ f.narrow i < f.wide i :=
  f.order m s.offset

theorem chain (m : i ∈ S.M) :
    s.bottom i ≤ s.leaf i ∧ s.fine i ≤ s.bottom i ∧ s.middle i ≤ s.fine i ∧
    s.first i ≤ s.middle i ∧ s.coarse i ≤ s.first i ∧ s.far i ≤ s.coarse i ∧
    s.narrow i ≤ s.far i ∧ s.wide i ≤ s.narrow i := by
  obtain ⟨a,b,c,d,e,g,h⟩ := s.order m
  exact ⟨s.contains ..,s.nested _ a.le,s.nested _ b.le,s.nested _ c,
    s.nested _ d.le,s.nested _ e.le,s.nested _ g.le,s.nested _ h.le⟩

theorem band (m : i ∈ S.M) (l : f.last i ≤ j₀) (h : j₀ ≤ f.wide i) :
    (s.cell i j₀).radius = Ticks.pow16 j₀ :=
  s.net.level (s.cells.span _ m _ l h) _

theorem bot (m : i ∈ S.M) : (s.bottom i).radius = Ticks.pow16 (f.last i) :=
  s.band m le_rfl (by have := s.order m; omega)

theorem lo (m : i ∈ S.M) : (s.fine i).radius = Ticks.pow16 (Model.lower (S:=S) i) :=
  s.band m (s.order m).1.le (by have := s.order m; omega)

theorem mid (m : i ∈ S.M) : (s.middle i).radius = Ticks.pow16 (Model.diam (S:=S) i) :=
  s.band m (by have := s.order m; omega) (by have := s.order m; omega)

theorem start (m : i ∈ S.M) : (s.first i).radius = Ticks.pow16 (f.start i) :=
  s.band m (by have := s.order m; omega) (by have := s.order m; omega)

theorem basic (m : i ∈ S.M) : (s.coarse i).radius = Ticks.pow16 (s.W i) :=
  s.band m (by have := s.order m; omega) (by have := s.order m; omega)

theorem outer (m : i ∈ S.M) : (s.far i).radius = Ticks.pow16 (s.U i) :=
  s.band m (by have := s.order m; omega) (by have := s.order m; omega)

theorem top (m : i ∈ S.M) : (s.narrow i).radius = Ticks.pow16 (f.narrow i) :=
  s.band m (by have := s.order m; omega) (by have := s.order m; omega)

theorem high (m : i ∈ S.M) : (s.wide i).radius = Ticks.pow16 (f.wide i) :=
  s.band m (by have := s.order m; omega) le_rfl

end Scene

end
end Voronoi.Plot
