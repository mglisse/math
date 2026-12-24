import Voronoi.Kite.Table
import Voronoi.Medians.Fork

/-!
# The two labels of an edge in a short graph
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

def labels (L₁ : ι → S.label) (a : ι × ι) := (L₁ a.1,L₁ a.2)

def Same (L₁ : ι → S.label) (V : Finset (ι × ι)) :=
  ∀ ⦃A⦄, A ∈ V → ∀ ⦃B⦄, B ∈ V → labels L₁ A = labels L₁ B

structure Lines (f : Model S p) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (r₀ : Fin h → ι × ι → I) : Prop where
  pair : ∀ i, ∀ A ∈ E₀, f.R.short (r₀ i A).val = labels L₁ A

theorem Lines.ends (t : Lines f E₀ L₁ r₀) (i : Fin h) (p : a₀ ∈ E₀) (e : Bool) :
    f.R.atEnd e (r₀ i a₀).val = L₁ (side e a₀) := by
  cases e
  · exact congrArg Prod.fst (t.pair i _ p)
  exact congrArg Prod.snd (t.pair i _ p)

theorem Lines.incident (t : Lines f E₀ L₁ r₀)
    (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (y : side e a₀ = side e c₀) (u v : Fin h) :
    f.R.atEnd e (r₀ u a₀).val = f.R.atEnd e (r₀ v c₀).val := by
  rw [t.ends u p,t.ends v q,y]

theorem Lines.common (t : Lines f E₀ L₁ r₀) (p : a₀ ∈ E₀) (q : c₀ ∈ E₀)
    (y : labels L₁ a₀ = labels L₁ c₀) (u v : Fin h) :
    f.R.short (r₀ u a₀).val = f.R.short (r₀ v c₀).val := by
  rw [t.pair u _ p,t.pair v _ q,y]

theorem Lines.row (t : Lines f E₀ L₁ r₀) (p : a₀ ∈ E₀) (u v : Fin h) :
    f.R.short (r₀ u a₀).val = f.R.short (r₀ v a₀).val :=
  t.common p p rfl u v

end
end Voronoi.Tines
