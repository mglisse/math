import Voronoi.Tape.Bound

/-!
# First count on the chosen marks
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

namespace Plan
variable (a : Plan s I β₁)

def Once := ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
  a.name none i = a.name none j → a.time i = a.time j → i = j

theorem first (sub : I ⊆ S.M) (eq : levels S.n = h)
    (m : a.Small K₀) (w : a.Once) (t : ∀ o, a.Test o b₁ C₁) (r n : ℕ) :
    I.card ≤ K₀ * price b₁ r h C₁ n :=
  a.count sub eq m (.inl ⟨fun i j l g => Subtype.ext (w i.property j.property l g),t⟩) r

def Known := ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
  a.name none i = a.name none j → Guard.band S i = Guard.band S j

def Overlap := ∀ e, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ ⦃k⦄, k ∈ I →
  a.name (some e) i = a.name (some e) j → a.name none i = a.name none k →
  a.time i ≤ a.time j → a.time j ≤ a.time k → Guard.band S i = Guard.band S j

theorem overlap (w : a.Overlap) :
    a.board.Overlap a.clock (color S I) :=
  fun e i j k l g u v => color_eq.mpr (w e i.property j.property k.property l g u v)

end Plan

end
end Voronoi.Tape
