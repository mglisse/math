import Voronoi.Tines.Pairs

/-!
# Repeated use of a short name at one copy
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

structure Rows (f : Model S p) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (r₀ : Fin h → ι × ι → I) (q : Finset S.label → β₁) (M : ℕ) : Prop
    extends Lines f E₀ L₁ r₀ where
  fixed : ∀ ⦃A⦄, A ∈ E₀ → ∀ u v, q (r₀ u A).val = q (r₀ v A).val
  price : ∀ V ⊆ E₀, Same L₁ V → ∀ e x, (∀ A ∈ V, side e A = x) →
    ∀ u, (∀ A ∈ V, ∀ B ∈ V, q (r₀ u A).val = q (r₀ u B).val) → V.card ≤ M

theorem price (t : Trial a₁ none E₀ M name L₁ ref r₀) (j : V₀ ⊆ E₀)
    (e : Bool) (x : ι) (one : ∀ A ∈ V₀, Endpoint.side e A = x)
    (z : ∀ A ∈ V₀, ∀ B ∈ V₀, name A = name B) : V₀.card ≤ M := by
  rcases V₀.eq_empty_or_nonempty with h|⟨B,h⟩
  · simp [h]
  refine le_trans (card_le_card ?_) (t.copies e x (name B))
  exact fun A g => mem_filter.mpr ⟨j g,one _ g,z _ g _ h⟩

theorem rows_of (t : Trial (Tape.plan s I q a₂ time scalar) none E₀ M names L₁ ref r₀) :
    Rows f E₀ L₁ r₀ q M := by
  have l : Lines f E₀ L₁ r₀ := ⟨fun i _ h => Rail.pair t h i⟩
  refine ⟨l,?_,?_⟩
  · intro A p u v
    exact (Tape.put_short (s:=s) (a:=a₂) (q:=q) |>.mp
      ((Rail.row t p u).trans (Rail.row t p v).symm)).2
  intro V sub z e x one u y
  apply price t sub e x one
  intro A g B h
  rw [←Rail.row t (sub g) u,←Rail.row t (sub h) u]
  exact (Tape.put_short (s:=s) (a:=a₂) (q:=q)).mpr ⟨l.common (sub g) (sub h) (z g h) u u,y _ g _ h⟩

end
end Voronoi.Tines
