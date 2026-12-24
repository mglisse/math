import Voronoi.Rail.Visit

/-!
# Two incidences at a common copy have a suffix path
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

abbrev Trial (a₁ : Tape.Plan s I β₁) (o₀ : Suffix.Role) (E₀ : Finset (ι × ι)) (M : ℕ)
    (name : ι × ι → β₁) (L₁ : ι → S.label) (ref : ι → I) (r₀ : Fin h → ι × ι → I) :=
  a₁.board.Trial a₁.clock o₀ E₀ h M name L₁ ref r₀

theorem room (t : Trial a₁ o₀ E₀ M name L₁ ref r₀)
    (l : u < v) (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (d : Bool)
    (z : Endpoint.side d a₀ = Endpoint.side d c₀) (y : Suffix.axis o₀ d = some e) :
    Voyage.Room a₁ e (r₀ u a₀) (r₀ v c₀) := by
  have i := (t.linked u a₀ p d).2
  have j := (t.linked v c₀ q d).2
  rw [z,y] at i
  rw [y] at j
  exact i.trans (Suffix.lower (Suffix.flip (a₁.board.near_symm e) j)
    (t.later u v l a₀ p c₀ q).le)

theorem sub (t : Trial a₁ o₀ E₀ M name L₁ ref r₀) (w : Fin m ↪o Fin h)
    {V : Finset (ι × ι)} (y : V ⊆ E₀) : Trial a₁ o₀ V M name L₁ ref (r₀ ∘ w) :=
  ⟨fun _ _ h => t.labels _ _ (y h),
    fun _ _ _ => (card_le_card (filter_subset_filter _ y)).trans (t.copies ..),
    fun _ _ h => t.used _ _ (y h),
    fun _ _ l _ p _ q => t.later _ _ (w.strictMono l) _ (y p) _ (y q),
    fun _ _ h => t.linked _ _ (y h),
    fun _ _ _ p _ q => t.cell _ _ _ (y p) _ (y q)⟩

end
end Voronoi.Rail
