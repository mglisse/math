import Voronoi.Inset.Unique
import Voronoi.Condense.Lists
import Voronoi.Compass.WideTest

/-!
# Spatial requirements on a short row
-/

namespace Voronoi.Inset

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Pointer Beacon
open Glint
variable {c₀ : Compass.Settings p}
variable {κ : Type} {key : Finset S.label → κ}

def row (f : Model S p) (key : Finset S.label → κ) (i : Finset S.label) :=
  (f.R.short i,key i)

structure Names (s : Scene f) (I : Finset (Finset S.label)) (key : Finset S.label → κ)
    : Prop where
  mem : I ⊆ S.M
  share : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → key i = key j → s.fine i ≤ s.bottom j
  spread : Condense.Spread f I (row f key)
  shade : ∀ i ∈ I, ∀ j ∈ I, color s false i = color s false j

theorem path (s : Scene f) (m : i ∈ S.M) : s.coarse i ≤ s.fine i :=
  s.nested _ (by have := s.order m; omega)

theorem order_lt (s : Scene f) (m : i ∈ S.M) : s.coarse i < s.fine i :=
  lt_of_le_not_ge (path s m) (fun u =>
    (Glint.short s m).not_ge (s.net.f.grow (Node.higher u)))

namespace Names
variable (a : Names s I key)
include a

theorem close (mi : i ∈ I) (mj : j ∈ I) (b : key i = key j) :
    dist (f.pos i) (f.pos j) ≤ 10*min (S.d i) (S.d j) := by
  have x : 10*dist (f.pos j) (f.pos i) ≤ S.d i :=
    Compass.small (a.mem mi) (a.mem mj) (a.share mi mj b) false
  have y : 10*dist (f.pos i) (f.pos j) ≤ S.d j :=
    Compass.small (a.mem mj) (a.mem mi) (a.share mj mi b.symm) false
  rw [dist_comm] at x
  rcases min_choice (S.d i) (S.d j) with h|h <;> rw [h] <;>
    linarith only [x,y,S.positive_d _ (a.mem mi),S.positive_d _ (a.mem mj)]

end Names

end
end Voronoi.Inset
