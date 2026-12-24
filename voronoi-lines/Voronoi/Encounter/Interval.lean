import Voronoi.Encounter.Middle

/-!
# All scalar keys are ready for the second count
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

variable {b₁ C₁ : ℕ} {β₁ : Type}

theorem first (c : Notches.Family s I b ε K₀ n m) (a : Notches.Chosen f I)
    {r : Finset S.label → β₁} (v : units I f.R.short r ≤ K₀)
    (t : ∀ o, (rows s I .middle b r).Test o b₁ C₁) :
    Tape.First s I K₀ b₁ C₁ :=
  ⟨_,rows s I .middle b r,Tape.paid v (Tape.no_cost c.long),a.once c _,t⟩

theorem second (c : Notches.Family s I b ε K₀ n m)
    (a : units I f.R.short (Notches.tick f) ≤ L₀)
    (t : ∀ e, (rows s I .middle b (Notches.tick f)).Test (some e) b₁ C₁) :
    Tape.Second s I (K₀+L₀) b₁ C₁ :=
  ⟨_,rows s I .middle b (Notches.tick f),Tape.paid (a.trans (Nat.le_add_left _ _))
    (Tape.no_cost (fun e => (c.long e).trans (Nat.le_add_right _ _))),c.fixed,
    .inl ⟨rfl,overlap c⟩,t⟩

theorem count (c : Notches.Family s I b ε K₀ n m) (eq : levels S.n = h)
    (x : ∀ J ⊆ I, Notches.Chosen f J → Sight.Select J L₀ (fun L => Tape.First s L K₀ b₁ C₁))
    (t : ∀ e, (rows s I .middle b (Notches.tick f)).Test (some e) b₁ C₁) (r : ℕ) :
    I.card ≤ K₀*((1+Tape.price b₁ r h C₁ n*L₀)*Tape.price b₁ r h C₁ n) := by
  obtain ⟨J,j,a,l⟩ := Notches.choose f I
  simpa only [mul_one] using Tape.pair c.mem eq c.band j (x _ j a)
    (Sight.Select.one (second c l.le t) (le_refl 1)) r

end
end Voronoi.Encounter
