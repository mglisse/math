import Voronoi.Shelter.Search

/-!
# The greedy reduction and the bottom node of each record
-/

namespace Voronoi.Shelter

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

theorem larger (s : Scene f) (q : Spatial.Packing (R3 × ℝ) 32 D₁) (b : D₁*2 ≤ n) :
    Depot.Larger S.M f.R (Cover f) s.coarse s.bottom (Guard.band S) n := by
  refine ⟨fun _ _ _ _ h => ⟨h.pair,h.band⟩,?_⟩
  intro I sub u h
  refine ⟨fun i => s.cell i D₀[u i],options s,fun j _ => (size s q j).trans b,?_,?_,?_,?_⟩
  · exact fun _ m => found s (sub m) (h _ m).1 (h _ m).2.near
  · intro i m
    apply s.nested
    have := (h i m).2.high s (sub m)
    omega
  · intro e l ml k mk i mi a c x y z v g
    exact (h i mi).2.passage (sub mi) (h i mi).1 (sub mk) (sub ml) a c x y z v g
  intro e i mi k mk a z
  exact (h i mi).2.single (sub mi) (h i mi).1 (sub mk) (h k mk).1 (h k mk).2 a z

theorem launch {h : ℕ} (a : Double.Launch S.M f.R s.coarse s.fine s.bottom s.leaf
    s.first w w' h F n) :
    Double.Launch S.M f.R s.coarse s.fine s.bottom s.bottom s.first w w' h F n := by
  obtain ⟨b,D,c,v⟩ := a.long
  exact ⟨a.size,a.begins,a.endAt,fun _ _ => le_rfl,a.low,a.wide,a.fine,
    b,D,c,fun e => (v e).relax a.leaf⟩

theorem stretch (s : Scene f) (e : Bool) :
    Depot.Stretch S.M (f.R.long e) s.wide s.coarse s.fine s.bottom :=
  fun _ m _ b a l v => Ramp.stretch s e m b a l (v.trans (s.chain m).1)

end
end Voronoi.Shelter
