import Voronoi.KiteRows.Select

/-!
# A local test for either choice of long row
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

open LocalFaces (code indices)
variable {r : Fin (n+1) → ι × ι → I}

def slots (χ : Option ℕ) := LocalFaces.steps (Fintype.card Bool) (rounds (Vista.steps χ))
def length (χ : Option ℕ) := slots χ+1
def cost (χ : Option ℕ) (M : ℕ) :=
  LocalFaces.cost (LocalForks.price M (Vista.steps χ)) (Fintype.card Bool) (slots χ)

theorem bound [Fintype ι] {r : Fin (length χ) → ι × ι → I}
    (a : ∀ F ⊆ E₀, LocalForks.Patch F → ∃ c, Listed s I e F L₁ name M r c τ) :
    Cheap E₀ (cost χ M) := by
  refine LocalFaces.select (Y₁:=poles f e r) (m:=rounds (Vista.steps χ))
    (fun i A => Rim.sign f e (r i A).val) le_rfl ?_
  intro V h t e' v w
  apply LocalPanels.Covered.bound (s:=false) (σ:=sense e') (L:=L₁)
    (Y:=poles f e (r ∘ indices t))
  intro F y p
  obtain ⟨c,d⟩ := a F (y.trans h) p
  exact selected d p.some t (enough _) (fun i A m => v i A (y m))
    (fun A m B l => w A (y m) B (y l))

end
end Voronoi.KiteRows
