import Voronoi.Ledge.Team
import Voronoi.Hinge.Bound
import Voronoi.Merger.Test

/-!
# A single remaining statement about a graph in angular order
-/

namespace Voronoi.Ledge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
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

def Bound (χ : Option ℕ) (n M B₀ : ℕ) :=
  ∀ {S : Sample R3 χ} {p : Plot.Parameters χ} {f : Model S p} {z : Setup f}
    {ι : Type} [Fintype ι] {E₀ : Finset (ι × ι)} {L₁ : ι → S.label}
    {I : Finset (Finset S.label)} {r₀ : Fin n → ι × ι → I},
    Table z E₀ L₁ r₀ M → Cheap E₀ B₀

theorem Bound.source [Fintype ι] (y : Bound χ n₀ M B₀)
    (t : Source z E₀ L₁ r₀ M) (l : n₀+3 ≤ h) :
    Cheap E₀ B₀ := by
  obtain ⟨_,w⟩ := t.trim l
  exact y w

def length (n₀ : ℕ) := n₀+4

theorem scalar_test (g₀ : Brace.Tools p) (y : Bound χ n₀ Joint.copies B₀)
    (l : Hinge.steps (length n₀) ≤ h) (g : Hinge.cost Hinge.boxesCount B₀ ≤ C₀)
    (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀) :
    (rows s I .middle b q₂).Test none h C₀ := by
  intro ι _ E₀ names L₁ ref r₀ t
  have v : Cheap E₀ (Hinge.cost Hinge.boxesCount B₀) := by
    apply Hinge.choose g₀.toTools Hinge.packing d.toClock t (Hinge.short d) l
    intro V sub nn y₀ r c x
    exact y.source (first g₀ d t sub nn r x (by unfold length; omega))
      (by unfold length; omega)
  exact fun w => (v w).trans (Nat.mul_le_mul_right _ g)

theorem scalar_bound (g₀ : Brace.Tools p) (y : Bound χ n₀ Joint.copies B₀)
    (l : Hinge.steps (length n₀) ≤ h) (g : Hinge.cost Hinge.boxesCount B₀ ≤ C₀)
    (m k₀ : ℕ) :
    Slabs.ShortTest p m 120 k₀ h C₀ := by
  intro S f s I b ε K₀ n q₂ S₀ _ d
  exact scalar_test g₀ y l g d

end
end Voronoi.Ledge
