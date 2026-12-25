import Voronoi.HingeRows.Select
import Voronoi.KiteRows.Price

/-!
# Long rows in the scalar order
-/

namespace Voronoi.HingeRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Hinge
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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {names : ι × ι → Tape.Row s β₁ Unit}
variable {t : Fin m → Fin h} {y₁ : ℝ} {a : Annuli m K}
variable {u₁ v₁ : Fin h} {H₀ B₀ : ℕ} {S₀ : Finset S.label → ℝ}
open Departure
variable {d' : Annuli m space}

def length (χ : Option ℕ) := steps (KiteRows.length χ)
def rate (χ : Option ℕ) := cost (KiteRows.length χ) (KiteRows.cost χ Joint.copies)

theorem test (g₀ : Tripod.Tools p) (l : length χ ≤ h) (g : rate χ ≤ B₀)
    (d : Slabs.Hub s I zone b ε K₀ n q) (e : Bool) :
    TapeRows.Test (rows s I zone b q) (some e) h B₀ := by
  apply select g₀ d.toClock (gaps d.toClock q e) (m:=KiteRows.length χ)
    (B₀:=KiteRows.cost χ Joint.copies) l g
  intro ι _ E names L ref x t a
  apply KiteRows.bound (s:=s) (e:=e) (name:=names) (L₁:=L)
    (r:=x ∘ t) (τ:=orient ε e)
  intro V u p
  obtain ⟨b,w,c,z⟩ := a V u p
  exact ⟨c,KiteRows.scalar d.toClock (screen g₀ d b w z) z.flight⟩

end
end Voronoi.HingeRows
