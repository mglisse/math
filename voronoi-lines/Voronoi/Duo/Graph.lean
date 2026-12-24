import Voronoi.Duo.Origin

/-!
# The short pair graph test without monotonicity of the radii
-/

namespace Voronoi.Duo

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

open Horizon (edges)
open Strides (step between)

variable {A₁ : Fin (2*n) → E₀ → Finset S.label}

/-- Interleave the tested rows with one spare row at a time.
The extra margin is used only on a repeated pair. -/
theorem graph (b : Rows s O T A₁) (test : Stations.AngleTest (χ:=χ) p.c n π) :
    Timeline.Cheap E₀ (Orders.density (π (levels S.n))) := by
  let L := S.inUnits O one_pos
  have g : Group L p.c p.J f.a f.t := Strides.translate f.group O
  let row : Fin n → Synchrony.Edges (edges E₀) → Finset S.label := fun i a => A₁ (step i) a
  apply Horizon.pay
  refine Copies.Price.sparse (test (levels S.n) L p.ε p.η p.J T f.t (edges E₀) ?_) S.rank_size
  refine ⟨p.units.toSetup,g.dir,g.cap,size f O,row,fun i a => f.R.x (row i a),
    (axis s false).e,(axis s false).norme,?_,?_,?_⟩
  · intro i a
    exact (b.loc _ _).pin (b.edge (step i) a)
  · intro i j l x a u h k
    have cmp := b.compare (S:=S) (E₀:=E₀) (A₁:=A₁) (r₀:=i) (r₁:=j) (a₀:=a) (a₁:=u) (x:=x) l h k
    have d := shift (axis s false) O cmp
    exact d
  intro i j l a
  have v := b.rise ((between l).1.trans (between l).2) a
  exact (b.loc (step i) a).shifted v

end
end Voronoi.Duo
