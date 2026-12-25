import Voronoi.TapeRows.Count

/-!
# The unique time and known color cases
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

variable (a : Plan s I β₁)

theorem first (sub : I ⊆ S.M) (eq : levels S.n = h)
    (m : a.Small K₀) (w : a.Once) (t : ∀ o, Test a o b₁ C₁) (n : ℕ) :
    I.card ≤ K₀ * price b₁ h C₁ n :=
  count a sub eq m (.inl ⟨fun i j l g => Subtype.ext (w i.property j.property l g),t⟩)

theorem second (sub : I ⊆ S.M) (eq : levels S.n = h)
    (m : a.Small K₀) (w : a.Known) (y : a.Ready)
    (l : f.R.Local I (Guard.band S) n)
    (t : ∀ e, Test a (some e) b₁ C₁) :
    I.card ≤ K₀ * price b₁ h C₁ n :=
  count a sub eq m (.inr ⟨fun i j x => color_eq.mpr (w i.property j.property x),
    a.ready y,colors l,t⟩)

end
end Voronoi.TapeRows
