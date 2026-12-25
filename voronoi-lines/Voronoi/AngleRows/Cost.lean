import Voronoi.AngleRows.Test

/-!
# A single length and price for all three choices of edge
-/

namespace Voronoi.AngleRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Ledge
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

open Endpoint

variable {z : Setup f} {t₀ : Fin l₀ ↪o Fin h} {v₂ v₃ : Fin h}
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {names : ι × ι → Tape.Row s ℕ Unit} {t₁₀ : Fin l₀ → Fin h}
variable {B₀ C₀ : ℕ}
variable {strong : Bool}


def rounds (χ : Option ℕ) (n : ℕ) := max (steps n) (TripodRows.steps χ)
def price (χ : Option ℕ) (n : ℕ) := max (cost n) (TripodRows.cost χ)

theorem joint (g₀ : Brace.Tools p) (space : Brace.Space m) (y : Aperture.Excludes χ k₀)
    (t : Pupil.Team s I b ε n m L₀ g Q₁ rep a) (r : Pupil.Chosen f I)
    (d : Merger.Rows s I g U₀ rep) :
    ∀ o, TapeRows.Test (Pupil.plan s I rep a) o (rounds χ k₀) (price χ k₀) := by
  rintro (_|e)
  · exact test g₀ space y (le_max_left ..) (le_max_left ..) t r d
  exact TripodRows.test g₀.toTools space.toSpace (le_max_right ..) (le_max_right ..) t e

end
end Voronoi.AngleRows
