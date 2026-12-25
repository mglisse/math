import Voronoi.LedgeRows.Price

/-!
# Choosing the same interior observations on every patch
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

def interior (y : l₀+3 ≤ h) : Fin l₀ ↪o Fin h :=
  OrderEmbedding.ofStrictMono (fun i => (⟨i.val+2,by omega⟩ : Fin h)) (by
    intro i j l
    simp only [Fin.lt_def] at *
    omega)

theorem table (t : Source z E₀ L₁ r₀ M) (l : l₀+3 ≤ h) :
    Ledge.Table z E₀ L₁ (r₀ ∘ interior l) M := by
  refine t.keep (u:=⟨0,by omega⟩) (v:=⟨1,by omega⟩)
    (w:=⟨l₀+2,by omega⟩) (by exact Nat.zero_lt_succ _) ?_ ?_
  · intro i
    change 1 < i.val+2
    omega
  intro i
  change i.val+2 < l₀+2
  omega

def ModeRule (z : Setup f) (E : Finset (ι × ι)) (r : Fin h → ι × ι → I)
    (w : Fin h → ι × ι → Bool × Bool) :=
  ∀ ⦃i : Fin h⦄, 0 < i.val → ∀ A ∈ E, Mode z (r i A).val (w i A).1 (w i A).2

theorem modes {w : Fin h → ι × ι → Bool × Bool}
    (a : ModeRule z E₀ r₀ w) (l : m+1+3 ≤ h) :
    Modes z E₀ (r₀ ∘ interior l) (w ∘ interior l) :=
  fun i A h => a (i:=interior l i.succ) (by exact Nat.zero_lt_succ _) A h

end
end Voronoi.LedgeRows
