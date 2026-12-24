import Voronoi.Ramp.Gap

/-!
# The two long endpoints enclose the entire wide path
-/

namespace Voronoi.Ramp

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i

theorem scale_gap (f : Model S p) (m : i ∈ S.M) (mj : j ∈ S.M) (o : ℤ)
    (l : D₀[i] + 500*f.q i < D₀[j]) :
    f.wide i < D₀[j] ∧ f.coarse o i < Model.lower (S:=S) j ∧
    Ticks.tick (f.t i)+100 < D₀[j] := by
  have v := f.w m o
  have u := f.enough m
  have r : Ticks.tick (f.t i) ≤ D₀[i] + f.q i + 1 := (f.raised m).2
  have q := (Model.middle mj).1
  unfold Model.wide
  omega

theorem height {A B : s.Cell} (a : A.radius ≤ B.radius) :
    A.height ≤ B.height := s.net.f.strict.le_iff_le.mp a

theorem strict {A B : s.Cell} (a : A.radius < B.radius) :
    A.height < B.height := s.net.f.strict.lt_iff_lt.mp a

theorem stretch (s : Scene f) (e : Bool) :
    Depot.Stretch S.M (f.R.long e) s.wide s.coarse s.fine s.leaf := by
  intro i mi j mj a l c
  obtain ⟨b,h,_⟩ := scale_gap f mj mi s.offset (descend mi mj a l c)
  have y : (s.wide j).radius ≤ (s.coarse i).radius := by
    rw [s.high mj,s.basic mi]
    exact Ticks.grow ((b.le.trans (f.front mi).1).trans (s.order mi).2.2.2.1.le)
  have z : (s.coarse j).radius < (s.fine i).radius := by
    rw [s.basic mj,s.lo mi]
    exact Ticks.strict h
  refine ⟨Node.compare (l.le.trans (s.contains ..)) (s.contains ..) (height (s:=s) y),?_⟩
  have t := strict (s:=s) z
  exact lt_of_le_not_ge (Node.compare (s.contains ..) c t.le) (fun u => t.not_ge (Node.higher u))

theorem above (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (l : s.coarse i < s.coarse j) (c : s.coarse j ≤ s.leaf i) :
    Ticks.tick (f.t j)+100 < D₀[i] :=
  (scale_gap f mj mi s.offset (descend mi mj a l c)).2.2

theorem cover (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (l : s.coarse i < s.coarse j) (c : s.coarse j ≤ s.leaf i)
    (u : s.coarse j ≤ s.leaf k) (v : Ticks.tick d ≤ Ticks.tick (f.t j)+100) :
    s.coarse i ≤ s.cell k (Ticks.tick d) := by
  have z := above s mi mj a l c
  have r : Ticks.tick d ≤ s.W i :=
    ((v.trans z.le).trans (f.front mi).1).trans (s.order mi).2.2.2.1.le
  have y : s.coarse i ≤ s.cell k (s.W i) :=
    Node.compare (l.le.trans u) (s.contains ..) le_rfl
  exact y.trans (s.nested _ r)

end
end Voronoi.Ramp
