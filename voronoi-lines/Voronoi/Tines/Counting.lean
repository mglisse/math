import Voronoi.Tines.Choice

/-!
# From the number of short names to the multiplicity needed at the median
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

def Uses (L₁ : ι → S.label) (r₀ : Fin h → ι × ι → I) (q : Finset S.label → β₁)
    (u : Fin h) (k : ℕ) (E₀ : Finset (ι × ι)) :=
  ∀ V ⊆ E₀, Same L₁ V → (V.image fun A => q (r₀ u A).val).card ≤ k

theorem single (z : ∀ A ∈ E₀, ∀ B ∈ E₀, labels L₁ A = labels L₁ B →
    q (r₀ u A).val = q (r₀ u B).val) : Uses L₁ r₀ q u 1 E₀ := by
  intro V sub h
  apply card_le_one.mpr
  intro x a y b
  obtain ⟨A,p,rfl⟩ := mem_image.mp a
  obtain ⟨B,r,rfl⟩ := mem_image.mp b
  exact z _ (sub p) _ (sub r) (h p r)

theorem group {γ : Type} {L : ι → γ}
    (z : ∀ V ⊆ E₀, ∀ e x, (∀ A ∈ V, side e A = x) →
      (∀ A ∈ V, ∀ B ∈ V, (L A.1,L A.2) = (L B.1,L B.2)) → V.card ≤ n) :
    Medians.Multiplicity E₀ L n := by
  intro e x y
  let V := E₀.filter fun A => side e A = x ∧ L (side (!e) A) = y
  have j : V ⊆ E₀ := filter_subset ..
  refine z _ j e x (fun _ m => (mem_filter.mp m).2.1) ?_
  intro A a B b
  obtain ⟨v,w⟩ := (mem_filter.mp a).2
  obtain ⟨v',w'⟩ := (mem_filter.mp b).2
  have r := congrArg L (v.trans v'.symm)
  have l := w.trans w'.symm
  cases e
  · exact Prod.ext r l
  exact Prod.ext l r

theorem Rows.count (t : Rows f E₀ L₁ r₀ q M) (z : Uses L₁ r₀ q u n E₀) :
    Medians.Multiplicity E₀ L₁ (M*n) := by
  apply group
  intro V j e x one h
  refine le_trans ?_ (Nat.mul_le_mul_left M (z V j h))
  refine card_le_mul_card_image (f:=fun A => q (r₀ u A).val) V M ?_
  intro a _
  refine t.price _ ((filter_subset ..).trans j)
    (fun _ m _ l => h _ (mem_filter.mp m).1 _ (mem_filter.mp l).1)
    e x (fun _ m => one _ (mem_filter.mp m).1) u ?_
  exact fun _ m _ l => (mem_filter.mp m).2.trans (mem_filter.mp l).2.symm

end
end Voronoi.Tines
