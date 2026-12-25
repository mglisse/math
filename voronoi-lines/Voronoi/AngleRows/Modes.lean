import Voronoi.FocalRows.Choices
import Voronoi.TripodRows.Test

/-!
# The first mark makes the two bits agree on overlaps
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


def colors (f : Model S p) (b : Frame R3) (r₀ : Fin h → ι × ι → I) (u : Fin h)
    (v : Fin h) (A : ι × ι) :=
  FocalRows.mode f b (r₀ v A).val (r₀ u A).val

theorem rule (t : Brace.Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c)
    (l : 0 < l₀) :
    LedgeRows.ModeRule (angular s b c ε rep) E₀ t.obs (colors f b t.obs ⟨0,l⟩) := by
  intro i li A a₀
  let j : Fin l₀ := ⟨0,l⟩
  have x := (t.valid i a₀).fixed
  have y := (t.valid j a₀).fixed
  have v : FocalRows.Valid f b c (t.obs i A).val (t.obs j A).val := by
    refine ⟨x,t.team.aim.caps,y.mem,Dial.common (t.table.rows.row a₀ i j) false,?_⟩
    change 100*ang f c (t.obs j A).val ≤ _
    linarith only [t.table.gap (show j < i from li) a₀ a₀,y.pos]
  exact v.mode

end
end Voronoi.AngleRows
