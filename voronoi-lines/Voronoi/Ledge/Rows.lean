import Voronoi.Ledge.Setup

/-!
# From separated test steps to a table of pairwise comparisons
-/

namespace Voronoi.Ledge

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
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

open Endpoint

variable {z : Setup f} {t₀ : Fin l₀ ↪o Fin h} {v₂ v₃ : Fin h}

structure Shared (z : Setup f) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (r₀ : Fin h → ι × ι → I) (M : ℕ) : Prop extends Tines.Lines f E₀ L₁ r₀ where
  caps : Stations.Caps S z.b
  unit : |z.ε| = 1
  panel : Vane.Panel E₀ z.c (Kite.left S L₁) (Kite.right S L₁)
    (Kite.poles f false r₀) (Kite.angles f false z.c r₀)
  count : Medians.Multiplicity E₀ L₁ M
  same : ∀ ⦃A⦄, A ∈ E₀ → ∀ u v, z.size (r₀ u A).val = z.size (r₀ v A).val
  move : ∀ ⦃A⦄, A ∈ E₀ → ∀ u v e,
    dist (point f e (r₀ u A).val) (point f e (r₀ v A).val) ≤ 40*z.size (r₀ u A).val

structure Source (z : Setup f) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (r₀ : Fin h → ι × ι → I) (M : ℕ) : Prop extends Shared z E₀ L₁ r₀ M where
  ready : ∀ ⦃u v⦄, u < v → ∀ ⦃A⦄, A ∈ E₀ → z.Entry (r₀ v A).val
  push : ∀ ⦃u v⦄, u < v → ∀ ⦃A⦄, A ∈ E₀ → ∀ ⦃C⦄, C ∈ E₀ →
    ∀ ⦃e⦄, side e A = side e C → ∀ j, z.Push e (r₀ v A).val (r₀ j C).val
  direct : ∀ ⦃u v w⦄, u < v → v < w → ∀ ⦃A⦄, A ∈ E₀ → ∀ ⦃C⦄, C ∈ E₀ →
    ∀ ⦃e⦄, side e A = side e C →
      z.Direct e (r₀ u C).val (r₀ v A).val ∨ z.Direct e (r₀ w C).val (r₀ v A).val

structure Table (z : Setup f) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (r₀ : Fin h → ι × ι → I) (M : ℕ) : Prop extends Shared z E₀ L₁ r₀ M where
  entry : ∀ i, ∀ ⦃A⦄, A ∈ E₀ → z.Entry (r₀ i A).val
  joined : ∀ ⦃A⦄, A ∈ E₀ → ∀ ⦃C⦄, C ∈ E₀ → ∀ ⦃e⦄, side e A = side e C →
    ∀ i j, z.Connect e (r₀ i A).val (r₀ j C).val

theorem Shared.sub (t : Shared z E₀ L₁ r₀ M) (l : V₀ ⊆ E₀) (y : Fin m ↪o Fin h) :
    Shared z V₀ L₁ (r₀ ∘ y) M :=
  ⟨⟨fun _ _ h => t.pair _ _ (l h)⟩,t.caps,t.unit,t.panel.sub l y,t.count.sub l,
   fun _ p _ _ => t.same (l p) _ _,fun _ p _ _ => t.move (l p) _ _⟩

theorem Table.sub (t : Table z E₀ L₁ r₀ M) (l : V₀ ⊆ E₀) (y : Fin m ↪o Fin h) :
    Table z V₀ L₁ (r₀ ∘ y) M :=
  ⟨t.toShared.sub l y,fun _ _ p => t.entry _ (l p),fun _ p _ q _ a _ _ =>
    t.joined (l p) (l q) a _ _⟩

end
end Voronoi.Ledge
