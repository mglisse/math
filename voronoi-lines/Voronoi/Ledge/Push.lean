import Voronoi.Ledge.Scalar

/-!
# Applying the scalar path bound between two copies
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

namespace First
variable (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀)
variable (t : Trial (rows s I .middle b q₂) none E₀ M names L₁ ref r₀)
include d t

theorem push (a : a₀ ∈ E₀) (y : c₀ ∈ E₀) (l : w < u) (r : u < v)
    (g : side e a₀ = side e c₀) (j : Fin h) :
    (scalar f b c ε S₀).Push e (r₀ w a₀).val (r₀ j c₀).val := by
  have z : Tines.Rows f E₀ L₁ r₀ q₂ M := Tines.rows_of t
  have mj := (r₀ j c₀).property
  have mk := (r₀ v c₀).property
  have h := z.row y j v
  have b₁ := z.fixed y j v
  have h₀ := d.held (r₀ w a₀).property (z.row a w u) (z.fixed a w u)
    (Hinge.strict t l a a) (Rail.room t r a y e g rfl)
  apply Clasp.move (z.incident a y g w v) (Dial.common h e) (Pointer.unit d.aim.sign e)
  · rw [dist_comm]
    change _ ≤ 40*S₀ (r₀ j c₀).val
    linarith only [d.station mj mk h b₁ e,d.positive mj]
  exact ⟨h₀.1,fun v => h₀.2 ((Clasp.force (d.mem (r₀ w a₀).property)).mp v)⟩

end First

end
end Voronoi.Ledge
