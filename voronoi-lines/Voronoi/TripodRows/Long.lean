import Voronoi.TripodRows.Pivot
import Voronoi.KiteRows.Price

/-!
# Long rows in the accuracy order
-/

namespace Voronoi.TripodRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Tripod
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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {A₀ : ℤ} {Q₁ : Finset S.label → R3} {r : Finset S.label → β₁}
variable {a : Bool → Finset S.label → Iris.Tag g}
open Departure
open Iris
variable {names : ι × ι → Tape.Row s β₁ (Iris.Tag g)}
variable {j₂ j₃ : Fin h} {B₀ : ℕ}

theorem listed (d : Pupil.Team s I b ε n m L₀ g Q₁ r a)
    (t : Trial (Pupil.plan s I r a) (some e) E₀ M names L₁ ref r₀)
    (w : LocalForks.Patch E₀) (y : Picks l₀ h) (g₀ : Tools p) (gap : Space m) :
    ∃ c, KiteRows.Listed s I e E₀ L₁ names M (picked r₀ y) c (orient ε e) := by
  obtain ⟨x₀,cl⟩ := cluster d t w y.cut
  obtain ⟨c,z⟩ := focus f (d.mem x₀.property)
  refine ⟨c,KiteRows.angular d.toData d.aim (cl.screen d t g₀ z gap) ?_⟩
  intro i A h
  exact ((cl.turn d t g₀ z h (y.step i) (y.before i)).ready
    (d.mem (r₀ (y.left i) A).property)).top

end
end Voronoi.TripodRows
