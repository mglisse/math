import Voronoi.Gate.Joined

/-!
# Cost of returning to all the marks
-/

namespace Voronoi.Gate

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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

def fine (n m : ℕ) := Fine.expense n + Depot.volume n * split n m
def cost (n m : ℕ) := Double.setup n + n*Depot.extra n (fine n m)

open Agreement

theorem split_bound (a : Bound depth₀ u) (b : Bound depth₀ v) :
    Bound depth₀ (fun h => split (u h) (v h)) := by
  have x := (a.add (.const 1)).mul (Once.short a)
  have f := Once.fee a
  unfold split Revisits.smaller Revisits.charge
  repeat' first | assumption | exact Bound.const _ | apply Bound.add | apply Bound.mul

theorem cost_bound (a : Bound depth₀ u) (b : Bound depth₀ v) :
    Bound depth₀ (fun h => cost (u h) (v h)) := by
  have h := (Once.early a).add ((Once.volume a).mul (split_bound a b))
  unfold cost Depot.extra Double.setup
  repeat' first | assumption | exact Bound.const _ | apply Bound.add | apply Bound.mul

end
end Voronoi.Gate
