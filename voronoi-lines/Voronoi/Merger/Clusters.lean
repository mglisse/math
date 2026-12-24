import Voronoi.Merger.Greedy
import Voronoi.Pupil.Escape

/-!
# Short rows admitted by one spatial cell and one angular descendant
-/

namespace Voronoi.Merger

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}
open Pupil
variable {U₀ : Finset S.label → g.Cell}
variable {key : Finset S.label → Inset.Key s} {t : Finset S.label → Tag g}
variable {b₁ C₁ : ℕ}

def scale (s : Scene f) (i : Finset S.label) := (s.fine i).radius

def Admits (s : Scene f) (g : Canopy.Net R3) (U₀ : Finset S.label → g.Cell)
    (i j : Finset S.label) :=
  f.R.short i = f.R.short j ∧ s.fine i ≤ s.bottom j ∧ cube g f j ≤ U₀ i

structure Rows (s : Scene f) (I : Finset (Finset S.label))
    (g : Canopy.Net R3) (U₀ : Finset S.label → g.Cell)
    (rep : Finset S.label → Finset S.label) : Prop
    extends Centers I (scale s) (Admits s g U₀) rep where
  valid : I ⊆ S.M

namespace Rows
variable (c : Rows s I g U₀ rep)
include c

theorem anchor (mi : i ∈ I) : rep i ∈ S.M := c.valid (c.mem _ mi)

theorem pair (mi : i ∈ I) : f.R.short (rep i) = f.R.short i :=
  (c.cover _ mi).1

theorem inside (mi : i ∈ I) : s.fine (rep i) ≤ s.bottom i :=
  (c.cover _ mi).2.1

theorem contains (mi : i ∈ I) : s.fine (rep i) ≤ s.leaf i :=
  (c.inside mi).trans (s.chain (c.valid mi)).1

theorem common (mi : i ∈ I) : cube g f i ≤ U₀ (rep i) :=
  (c.cover _ mi).2.2

theorem along : Along f I g rep :=
  fun _ x _ y _ h => ⟨_,c.common x,by rw [h]; exact c.common y⟩

end Rows

end
end Voronoi.Merger
