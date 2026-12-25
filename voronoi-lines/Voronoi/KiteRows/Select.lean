import Voronoi.KiteRows.Shift

/-!
# Retaining both signs on one patch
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

theorem selected (a : Listed s I e E₀ L₁ name M r c τ) (p : E₀.Nonempty)
    (t : Fin (m+1) ↪o Fin n) (big : 6 ≤ m+1)
    (v : ∀ i, ∀ A ∈ E₀, Rim.sign f e (r (indices t i) A).val = e')
    (w : ∀ A ∈ E₀, ∀ B ∈ E₀, ∀ i j,
      code (poles f e r) A (t i) = code (poles f e r) B (t j)) :
    ∃ b l z d, LocalPanels.Chart E₀ L₁ (poles f e (r ∘ indices t)) false (sense e') M
      (Vista.steps χ) b l z d := by
  obtain ⟨b,l,z,y⟩ := LocalFaces.ready a.panel p t w
  exact ⟨_,_,_,_,chart (a.toScreen.sub Subset.rfl (indices t)) y
    (a.shift _ b l z y) v big⟩

def rounds (k : ℕ) := LocalForks.width k + (2*k+1+1)

theorem enough (k : ℕ) : 6 ≤ rounds k + 1 := by
  unfold rounds LocalForks.width
  omega

end
end Voronoi.KiteRows
