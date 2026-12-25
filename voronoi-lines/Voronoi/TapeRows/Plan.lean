import Voronoi.SuffixRows.Upper
import Voronoi.Tape.Record
import Voronoi.Charges.Depth

/-!
# The graph test for a selection plan
-/

namespace Voronoi.TapeRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Tape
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

def Test (a : Plan s I β₁) (o : Suffix.Role) (b C : ℕ) :=
  SuffixRows.Test a.board a.clock o b Joint.copies C

def price (b h C D : ℕ) := SuffixRows.cost b (Charges.depth h) (Tape.height h) C D

theorem price_rate {y : ℕ → ℕ} (a : Tier.Rate .height 0 y)
    (g : Tier.Rate .height 1 u) (l : Tier.Rate .height 1 v) :
    Tier.Rate .height 1 (fun h => price (y h) h (u h) (v h)) :=
  SuffixRows.cost_rate a (((Tier.Room.const 2).mul .var).add (.const 2)) g l

theorem rate (b : ℕ) (g : Tier.Rate .height 1 u) (l : Tier.Rate .height 1 v) :
    Tier.Rate .height 1 (fun h => price b h (u h) (v h)) :=
  price_rate (.const _) g l

end
end Voronoi.TapeRows
