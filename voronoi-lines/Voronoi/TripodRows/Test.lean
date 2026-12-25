import Voronoi.TripodRows.Long

/-!
# A sparsity bound for long pairs with angular names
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

def steps (χ : Option ℕ) := 3*(2*KiteRows.length χ+4)
def cost (χ : Option ℕ) := KiteRows.cost χ Joint.copies

theorem test (g₀ : Tools p) (gap : Space m) (l : steps χ ≤ h) (z : cost χ ≤ B₀)
    (d : Pupil.Team s I b ε n m L₀ g Q₁ r a) (e : Bool) :
    TapeRows.Test (Pupil.plan s I r a) (some e) h B₀ := by
  apply LocalTrials.test l z
  intro ι _ E₀ names L₁ ref r₀ t
  let y := picks (KiteRows.length χ) (2*KiteRows.length χ+4) le_rfl
  exact KiteRows.bound (s:=s) (e:=e) (name:=names) (L₁:=L₁)
    (r:=picked r₀ y) (τ:=orient ε e) fun _ sub w => listed d (t _ sub w) w y g₀ gap

end
end Voronoi.TripodRows
