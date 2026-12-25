import Voronoi.LedgeRows.Select

/-!
# Weighted cost of locally chosen frames on short rows
-/

namespace Voronoi.LedgeRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Ledge Aperture
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {names : ι × ι → Tape.Row s ℕ Unit} {t₁₀ : Fin l₀ → Fin h}
variable {B₀ C₀ : ℕ}
variable {strong : Bool}

open LocalFaces (code indices)
variable {r : Fin (m+1) → ι × ι → I} {w₀ : Fin (m+1) → ι × ι → Bool × Bool}

def slots (n : ℕ) := LocalFaces.steps (Fintype.card (Bool × Bool)) (KiteRows.rounds n)
def length (n : ℕ) := slots n+1
def cost (n M : ℕ) :=
  LocalFaces.cost (LocalForks.price M n) (Fintype.card (Bool × Bool)) (slots n)

theorem bound [Fintype ι] {r : Fin (length n) → ι × ι → I}
    {w₀ : Fin (length n) → ι × ι → Bool × Bool}
    (y : Excludes χ n)
    (a : ∀ F ⊆ E₀, LocalForks.Patch F →
      ∃ z : Setup f, z.ε = ε ∧ Ledge.Table z F L₁ r M ∧ Modes z F r w₀) :
    Cheap E₀ (cost n M) := by
  refine LocalFaces.select (Y₁:=Kite.poles f false r) (m:=KiteRows.rounds n) w₀ le_rfl ?_
  intro V h t q v w
  apply LocalPanels.Covered.bound (s:=q.1) (σ:=orient ε q.1) (L:=L₁)
    (Y:=Kite.poles f false (r ∘ indices t))
  intro F u p
  obtain ⟨z,rfl,b,d⟩ := a F (u.trans h) p
  exact selected y b d p.some t q (fun i A m => v i A (u m))
    (fun A m B l => w A (u m) B (u l))

end
end Voronoi.LedgeRows
