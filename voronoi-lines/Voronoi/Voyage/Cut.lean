import Voronoi.Voyage.Station

/-!
# Reaching a mark from an occurrence in the suffix
-/

namespace Voronoi.Voyage

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

abbrev Room (a : Tape.Plan s I β₁) (e : Bool) (x y : I) :=
  Suffix.Path a.clock (a.board.near e) (a.clock x) x y

theorem Room.later (h : Room a₁ e x₀ y₀) :
    a₁.time x₀.val ≤ a₁.time y₀.val :=
  Suffix.valid (u:=a₁.clock) h le_rfl

theorem Room.common (h : Room a₁ e x₀ y₀) :
    f.R.atEnd e x₀.val = f.R.atEnd e y₀.val :=
  a₁.atEnd h

def step (a : Tape.Plan s I β₁) (e : Bool) (x k l : I) :=
  Room a e x k ∧ Room a e x l ∧ a.board.near e k l

theorem Room.steps (h : Room a₁ e x₀ y₀) :
    Relation.ReflTransGen (step a₁ e x₀) x₀ y₀ := by
  induction h with
  | refl => exact .refl
  | tail x y ih => exact ih.tail ⟨x,x.tail y,y.2.2⟩

end
end Voronoi.Voyage
