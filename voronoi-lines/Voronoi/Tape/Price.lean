import Voronoi.Tape.Color

/-!
# Applying the common selection price to three roles
-/

namespace Voronoi.Tape

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Suffix
variable {zone : Zone} {b₁ C₁ D₂' : ℕ} {β₁ γ₁ τ : Type}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

def price (b r h C D : ℕ) := Suffix.cost b r (height h) C D

open Agreement

theorem price_bound (b : ℕ) (u₀ : Bound depth₀ u) (v₀ : Bound depth₀ v) :
    Bound depth₀ (fun h => price b depth₀ h (u h) (v h)) := by
  have x : Bound 0 height := ((Bound.const 2).mul Bound.var).add (.const 2)
  have g : Bound depth₀ (fun h => Joint.price b depth₀ (height h) (u h)) :=
    ((Joint.payment_bound b depth₀).input (((Bound.const 2).mul x).add (.const 2))).mul
      ((Bound.const 1).add ((Bound.const 2).mul u₀))
  exact ((Lookup.cost_bound 3 g).mul (Bound.const 3)).add
    ((Deadline.cost_bound g v₀).mul (Bound.const 4))

end
end Voronoi.Tape
