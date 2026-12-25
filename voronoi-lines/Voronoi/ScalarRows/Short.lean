import Voronoi.ScalarRows.Modes

/-!
# The short-pair graph test in the scalar order
-/

namespace Voronoi.ScalarRows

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


def length (k : ℕ) := HingeRows.steps (LedgeRows.steps k)
def cost (k : ℕ) := HingeRows.cost (LedgeRows.steps k) (LedgeRows.cost k Joint.copies)

theorem short (g₀ : Brace.Tools p) (y : Aperture.Excludes χ k₀)
    (l : length k₀ ≤ h) (o : cost k₀ ≤ B₀)
    (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀) :
    TapeRows.Test (rows s I .middle b q₂) none h B₀ := by
  apply HingeRows.select g₀.toTools d.toClock (Hinge.short d) (m:=LedgeRows.steps k₀)
    (B₀:=LedgeRows.cost k₀ Joint.copies) l o
  intro ι _ E names L ref x t a
  apply LedgeRows.source (ε:=ε) (L₁:=L) (f:=f) (r₀:=x ∘ t)
    (w:=code f b ε S₀ (x ∘ t)) y le_rfl
  intro V u p
  obtain ⟨b,w,c,z⟩ := a V u p
  have v := Ledge.first g₀ d b Subset.rfl p.some w z (LedgeRows.enough _)
  exact ⟨_,rfl,v,rule v⟩

end
end Voronoi.ScalarRows
