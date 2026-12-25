import Voronoi.LocalPanels.Cost
import Voronoi.Kite.Angular

/-!
# Converting data on a short path of long pairs to a chart
-/

namespace Voronoi.KiteRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Kite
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

theorem chart (a : Screen s I e E₀ L₁ name M r₀ c τ)
    (w : Vane.Ready E₀ b l₁ l₂ (left S L₁) (right S L₁) (poles f e r₀) (angles f e c r₀))
    (y : Shift s e E₀ L₁ r₀)
    (same : ∀ i, ∀ A ∈ E₀, Rim.sign f e (r₀ i A).val = e')
    (big : 6 ≤ h) :
    LocalPanels.Chart E₀ L₁ (poles f e r₀) false (sense e') M (Vista.steps χ) b
      l₁ l₂ (angles f e c r₀) := by
  have g : Vista.Rows s e b (sense e') l₁ l₂ E₀ L₁ name M
      (fun i A => (r₀ i A).val) (angles f e c r₀) := by
    refine ⟨sense_abs _,w.windows,?_,a.cell,a.label,a.price,
      fun i j _ p _ q => a.close i j p q,?_⟩
    · intro i A h
      rw [← same i A h]
      exact a.entry b w _ _ h
    intro i j k l r A p C q t
    rw [← same j A p]
    exact y _ _ _ l r _ p _ q t
  refine ⟨w,g.sign,g.multiplicity big,?_⟩
  intro G t k A B C D h
  exact (g.sub k).path le_rfl (t.sub k) h

end
end Voronoi.KiteRows
