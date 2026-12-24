import Voronoi.Rail.Shift

/-!
# Label and cell identities of an arbitrary trial
-/

namespace Voronoi.Rail

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}

theorem row (t : Trial a₁ o₀ E₀ M name L₁ ref r₀) (p : a₀ ∈ E₀) (u : Fin h) :
    a₁.name o₀ (r₀ u a₀).val = name a₀ :=
  t.used u _ p

theorem pair (t : Trial a₁ o₀ E₀ M name L₁ ref r₀) (p : a₀ ∈ E₀) (u : Fin h) :
    f.R.pair o₀ (r₀ u a₀).val = (L₁ a₀.1,L₁ a₀.2) := by
  apply Prod.ext
  · have x := (t.labels u _ p false).symm
    change (a₁.board.trio.pair o₀ (r₀ u a₀)).1 = _ at x
    rw [Tape.Plan.board,Tape.pulled] at x
    exact x
  have x := (t.labels u _ p true).symm
  change (a₁.board.trio.pair o₀ (r₀ u a₀)).2 = _ at x
  rw [Tape.Plan.board,Tape.pulled] at x
  exact x

theorem near (t : Trial a₁ (some e) E₀ M name L₁ ref r₀) (p : a₀ ∈ E₀) (u : Fin h) :
    L₁ a₀.1 = f.R.atEnd e (r₀ u a₀).val := (congrArg Prod.fst (pair t p u)).symm

theorem far (t : Trial a₁ (some e) E₀ M name L₁ ref r₀) (p : a₀ ∈ E₀) (u : Fin h) :
    L₁ a₀.2 = f.R.z (r₀ u a₀).val := (congrArg Prod.snd (pair t p u)).symm

theorem cell (t : Trial a₁ (some e) E₀ M name L₁ ref r₀)
    (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (y : a₀.2 = c₀.2) (u v : Fin h) :
    s.coarse (r₀ u a₀).val = s.coarse (r₀ v c₀).val :=
  congrArg Subtype.val (t.cell u v a₀ p c₀ q (by simp) y)

end
end Voronoi.Rail
