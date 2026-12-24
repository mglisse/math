import Voronoi.Tines.Counting

/-!
# Using the first short contact to set all angular windows
-/

namespace Voronoi.Tines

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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
open Endpoint
variable {γ₁ : Type} {a₂ : Bool → Finset S.label → γ₁} {time : Finset S.label → ℕ}
variable {scalar : Bool} {names : ι × ι → Tape.Row s β₁ γ₁}

theorem Lines.panel (t : Lines f E₀ L₁ r₀) (mem : I ⊆ S.M)
    (w : Vane.Table E₀ (Kite.angles f false c r₀))
    (l : ∀ i, ∀ a ∈ E₀, ∀ z ∈ E₀,
      Vane.Tilt c (S.L (L₁ z.1)) (Kite.angles f false c r₀ i a) ∧
      Vane.Tilt c (S.L (L₁ z.2)) (Kite.angles f false c r₀ i a)) :
    Vane.Panel E₀ c (Kite.left S L₁) (Kite.right S L₁)
      (Kite.poles f false r₀) (Kite.angles f false c r₀) := by
  refine ⟨w,?_,?_,fun _ _ _ => rfl,l⟩
  · intro j a _
    have i := mem (r₀ j a).property
    exact norm_normal i (Dial.role f i false)
  intro i a y
  have x : L₁ a.1 = f.R.atEnd false (r₀ i a).val := (t.ends i y false).symm
  rw [Kite.left,x]
  exact normal_orth ..

end
end Voronoi.Tines
