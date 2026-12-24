import Voronoi.Encounter.Exit

/-!
# Pricing both scalar cases from the remaining graph estimates
-/

namespace Voronoi.Encounter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}
open Voyage

theorem low_bound (b₁ : ℕ) (u₁ : Agreement.Bound depth₀ u)
    (l : ∀ h, Low p h b₁ (u h)) : Solves p .low depth₀ := by
  intro v v₁
  exact ⟨_,(Tape.price_bound b₁ u₁ v₁).mul (.const Scalar.colors),fun h => low (l h) (v h) depth₀⟩

theorem middle_bound (b₁ : ℕ) (u₁ : Agreement.Bound depth₀ u)
    (x : ∀ h, First p m h b₁ (u h) L₀) (y : ∀ h, Second p m h b₁ (u h)) :
    Solves p .middle depth₀ := by
  intro v v₁
  have t := Tape.price_bound b₁ u₁ v₁
  have r := (Agreement.Bound.const (r:=depth₀) 1).add (t.mul (.const L₀))
  exact ⟨_,((r.mul t).mul (.const (Notches.colors m))).mul (.const Scalar.colors),
    fun h => mid (x h) (y h) (v h) depth₀⟩

end
end Voronoi.Encounter
