import Voronoi.Tines.Rows
import Voronoi.Kite.Scalar

/-!
# Choosing different steps on different rows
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

theorem Lines.pick (t : Lines f E₀ L₁ r₀) (sub : V₀ ⊆ E₀) (k : Fin m → ι × ι → Fin h) :
    Lines f V₀ L₁ (Kite.pick r₀ k) :=
  ⟨fun _ _ h => t.pair _ _ (sub h)⟩

theorem Rows.pick (t : Rows f E₀ L₁ r₀ q M) (sub : V₀ ⊆ E₀) (k : Fin m → ι × ι → Fin h) :
    Rows f V₀ L₁ (Kite.pick r₀ k) q M := by
  refine ⟨t.toLines.pick sub k,fun _ h _ _ => t.fixed (sub h) _ _,?_⟩
  intro V j z e x one u y
  rcases V.eq_empty_or_nonempty with h|⟨B,h⟩
  · simp [h]
  refine t.price _ (j.trans sub) z e x one (k u B) ?_
  intro A g C l
  exact (t.fixed (sub (j g)) _ (k u A)).trans ((y _ g _ l).trans (t.fixed (sub (j l)) _ _))

theorem Rows.sub (t : Rows f E₀ L₁ r₀ q M) (j : V₀ ⊆ E₀) (k : Fin m → Fin h) :
    Rows f V₀ L₁ (r₀ ∘ k) q M := t.pick j (fun i _ => k i)

end
end Voronoi.Tines
