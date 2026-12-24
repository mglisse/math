import Voronoi.Mast.Time

/-!
# The order of visits within and between names
-/

namespace Voronoi.Mast

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Bend (Small reach)
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}

theorem Band.unique (h : Band f i j) (s : Scene f) (z : Shelter.Clean f)
    (l : Ticks.index (f.q i) = Ticks.index (f.q j)) :
    scaleAt s i = scaleAt s j := by
  have u : s.W i = s.W j := by
    rcases lt_trichotomy (s.W i) (s.W j) with v|v|v
    · have a : D₀[i]+1000*f.q i < D₀[j] := s.chart.gap h.mem h.later l v
      have := h.gap s z
      have := f.enough h.mem
      omega
    · exact v
    have a : D₀[j]+1000*f.q j < D₀[i] := s.chart.gap h.later h.mem l.symm v
    have := h.symm.gap s z
    have := f.enough h.later
    omega
  have y : s.U i = s.U j := s.chart.decode h.mem h.later u
  unfold scaleAt
  rw [s.outer h.mem,s.outer h.later,y]

theorem Names.order (b : Names f I name) (z : Shelter.Clean f) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (h : name i = name j) (l : scaleAt s i < scaleAt s j)
    (x : ¬ Again f name i j) (y : ¬ Again f name j i) :
    Guard.band S i < Guard.band S j := by
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with t|t|t
  · exact t
  · have g : Band f i j := ⟨b.sub mi,b.sub mj,b.small _ mi,b.small _ mj,a,t⟩
    rcases lt_trichotomy (Ticks.index (f.q i)) (Ticks.index (f.q j)) with v|v|v
    · exact (x ⟨g,h,v⟩).elim
    · exact (l.ne (g.unique s z v)).elim
    exact (y ⟨g.symm,h.symm,v⟩).elim
  exact (l.not_ge ((b.later s mj mi a.symm h.symm t).le.trans
    (upper s (b.sub mi) (b.small _ mi)))).elim

theorem times (b : Sorted f I name) (z : Shelter.Clean f) (o : Branches.Traversal w) :
    Revisits.Times I f.R.short name (w ∘ s.far) f.H (scaleAt s) (Again f name) := by
  refine ⟨fun _ m => upper s (b.sub m) (b.small _ m),
    fun _ mi _ mj a l => (b.branch s o mi mj a l).le,?_,
    fun _ mi _ mj _ mk _ ml => b.separate mi mj mk ml⟩
  intro i mi j mj a l h x y
  exact b.later s mj mi a.symm h.symm
    (b.toNames.order z mj mi a.symm h.symm (b.branch s o mi mj a l) y x)

end
end Voronoi.Mast
