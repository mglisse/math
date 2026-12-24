import Voronoi.Brace.Select

/-!
# Separation and the common inner direction for all selected rows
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

theorem cap (i : Fin l₀) (h : a₀ ∈ E₀) :
    ang f c (t.obs i a₀).val ≤ 10^42*theta f (t.obs i a₀).val :=
  t.cluster.cap t.team t.trial t.focus h (t.before i a₀) false

theorem upper (i : Fin l₀) (A : ι × ι) :
    ang f c (t.obs i A).val ≤ 1/10000 := t.focus.small (t.team.mem (t.obs i A).property) false

theorem angles : Vane.Table E₀ (Kite.angles f false c t.obs) := by
  refine ⟨fun i _ h => (t.valid i h).fixed.pos,fun i A _ => t.upper i A,?_⟩
  intro i j l A p B q
  have x := (t.obs i A).property
  have y := (r₀ (y₁.right j) B).property
  have v := t.team.grid.split x y ((Iris.later y x).mp
    (t.trial.later _ _ (t.behind l A) _ q _ p))
  have a := (mul_le_mul_of_nonneg_right t.space.extra (tp f (t.team.mem x)).le).trans v.le
  change Vane.rate*ang f c (t.obs i A).val ≤ ang f c (t.obs j B).val
  linarith only [a,mul_le_mul_of_nonneg_left (t.cap i p) Vane.positive.le,
    (t.use j q).low,tp f (t.team.mem y)]

theorem table : Clip.Table s I g U₀ rep E₀ L₁ t.obs M c := by
  refine ⟨t.data,t.rows.pick Subset.rfl t.step,fun _ _ h => (t.valid _ h).fixed,t.angles,?_⟩
  intro i j A p B q
  rw [show rep (t.obs j B).val = rep (r₀ y₁.cut B).val from t.rows.fixed q _ _]
  exact (t.cluster.above t.team t.trial p (t.before i A)).trans
    ((t.cluster.below q).trans (t.data.common (r₀ y₁.cut B).property))

end Base

end
end Voronoi.Brace
