import Voronoi.ScalarRows.Short

/-!
# Joining the two scalar sparsity tests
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


def rounds (χ : Option ℕ) (k : ℕ) := max (HingeRows.length χ) (length k)
def price (χ : Option ℕ) (k : ℕ) := max (HingeRows.rate χ) (cost k)

theorem first (g₀ : Brace.Tools p) (y : Aperture.Excludes χ k₀)
    (c : Notches.Family s I b ε K₀ n m) (a : Notches.Chosen f I) :
    Sight.Select I (Slabs.loss 120)
      (fun J => TapeRows.First s J K₀ (rounds χ k₀) (price χ k₀)) := by
  apply (Slabs.split c a 120).map
  rintro J _ _ ⟨name,S₀,t⟩
  refine ⟨_,rows s J .middle b name,Tape.paid t.paid (Tape.no_cost t.long),
    t.chosen.once t.toFamily _,?_⟩
  rintro (_|e)
  · exact short g₀ y (le_max_right ..) (le_max_right ..) t
  exact HingeRows.test g₀.toTools (le_max_left ..) (le_max_left ..)
    (Slabs.middle t.toClock t.near) e

theorem second (g₀ : Brace.Tools p) (c : Notches.Family s I b ε K₀ n m)
    (a : units I f.R.short (Notches.tick f) ≤ L₀) (k : ℕ) :
    TapeRows.Second s I (K₀+L₀) (rounds χ k) (price χ k) :=
  ⟨_,rows s I .middle b (Notches.tick f),Tape.paid (a.trans (Nat.le_add_left _ _))
    (Tape.no_cost (fun e => (c.long e).trans (Nat.le_add_right _ _))),c.fixed,
    .inl ⟨rfl,Encounter.overlap c⟩,HingeRows.test g₀.toTools (le_max_left ..)
      (le_max_left ..) (Slabs.middle c.toClock c.near)⟩

end
end Voronoi.ScalarRows
