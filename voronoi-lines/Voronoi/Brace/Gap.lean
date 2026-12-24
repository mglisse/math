import Voronoi.Brace.Block

/-!
# Angular slack for all observations beyond the reserved step
-/

namespace Voronoi.Brace

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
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
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

namespace Base
variable (t : Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c)
include t

theorem ready (i : Fin l₀) (p : a₀ ∈ E₀) :
    10^85*theta f t.x₀.val ≤ accuracy*ang f c (t.obs i a₀).val := by
  have x := (r₀ (y₁.right i) a₀).property
  have y := t.x₀.property
  have u := t.team.grid.split y x ((Iris.later x y).mp
    (t.cluster.start _ (y₁.before i) _ p))
  have v := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right t.space.frame (tp f (t.team.mem y)).le).trans u.le) accurate.le
  rw [←mul_assoc,Tripod.af] at v
  linarith only [v,tp f (t.team.mem y),mul_le_mul_of_nonneg_left (t.use i p).low accurate.le]

theorem far (i : Fin l₀) (p : a₀ ∈ E₀) :
    10^85*theta f t.x₀.val ≤ ang f c (t.obs i a₀).val :=
  (t.ready i p).trans (mul_le_of_le_one_left (t.valid i p).fixed.pos.le Tripod.unit)

theorem tilt (i : Fin l₀) (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (x : S.label)
    (mx : x ∈ (r₀ y₁.cut c₀).val) : Vane.Tilt c (S.L x) (ang f c (t.obs i a₀).val) := by
  apply t.focus.tilt t.tools.toTools (t.team.mem (r₀ y₁.cut c₀).property) mx .stable
  have a := t.team.grid.within t.x₀.property (r₀ y₁.cut c₀).property (t.cluster.stop _ q)
  have w := t.cluster.close t.team.grid t.focus q
  change 100*(theta f (r₀ y₁.cut c₀).val + _) ≤ _
  linarith only [a,w,tp f (t.team.mem t.x₀.property),t.ready i p]

end Base

end
end Voronoi.Brace
