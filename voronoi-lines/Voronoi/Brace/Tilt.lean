import Voronoi.Brace.Gap

/-!
# A common pole for the short pairs
-/

namespace Voronoi.Brace

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

namespace Base
variable (t : Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c)
include t

theorem panel :
    Vane.Panel E₀ c (Kite.left S L₁) (Kite.right S L₁)
      (Kite.poles f false t.obs) (Kite.angles f false c t.obs) := by
  apply t.table.rows.panel t.team.mem t.angles
  intro i A p B q
  have x := t.team.mem (r₀ y₁.cut B).property
  have y : L₁ B.1 = f.R.atEnd false (r₀ y₁.cut B).val := (t.rows.ends y₁.cut q false).symm
  have z : L₁ B.2 = f.R.atEnd true (r₀ y₁.cut B).val := (t.rows.ends y₁.cut q true).symm
  rw [y,z]
  exact ⟨t.tilt i p q _ (Dial.role f x false),t.tilt i p q _ (Dial.role f x true)⟩

theorem count (d : 4 ≤ l₀) :
    Medians.Multiplicity E₀ L₁ (M*Clip.cost) := t.table.count d

end Base

end
end Voronoi.Brace
