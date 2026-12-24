import Voronoi.Voyage.Ends

/-!
# Paying for all jumps in the suffix at small readings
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

open Scalar

theorem self (c : Clock s I .low b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (l : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b j) (e) :
    10^21 * (s.coarse j).radius ≤ S.r j * delta f e i j := by
  simpa only [max_self] using c.capacity mi mj mj rfl rfl l l e

theorem paid (c : Clock s I .low b ε K₀ n) (mi : i ∈ I)
    (l : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b x₀.val)
    (x : Room (rows s I .low b (Guard.band S)) e x₀ y₀)
    (y : Room (rows s I .low b (Guard.band S)) e x₀ z₀)
    (w : (rows s I .low b (Guard.band S)).board.near e y₀ z₀) :
    Paid s e y₀.val z₀.val (S.r z₀.val * delta f e i z₀.val) := by
  have v := later_low l y
  have mj := y₀.property
  have mk := z₀.property
  simp only [Suffix.Board.near,Tape.Plan.board,Scalar.short,Scalar.long] at w
  rcases w with ⟨h,t⟩|⟨_,r⟩
  · exact ⟨_,key s (c.mem mj) (c.mem mk) h (c.here _ mj) (c.here _ mk) e,
      c.capacity mi mk mj h t v (later_low l x) e⟩
  exact ⟨_,coarse (c.mem mj) (c.mem mk) r e,self c mi mk v e⟩

end
end Voronoi.Voyage
