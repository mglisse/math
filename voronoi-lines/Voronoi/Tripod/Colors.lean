import Voronoi.Tripod.Pivot

/-!
# Common ancestors of the observations before the cut
-/

namespace Voronoi.Tripod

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
variable {d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a}
variable {names : ι × ι → Tape.Row s β₁ (Iris.Tag g)}
variable {j₂ j₃ : Fin h} {B₀ : ℕ}

theorem radius (d : Grid f I Q₁ g m) (x₀ y₀ : I) :
    (regionAt g f x₀ y₀).radius = size f x₀.val :=
  g.level (d.inside x₀.property) _

namespace Cluster
variable (cl : Cluster g f E₀ r₀ u x₀ y₀)
include cl

theorem below (p₁ : a₀ ∈ E₀) :
    regionAt g f x₀ y₀ ≤ cube g f (r₀ u a₀).val :=
  (cl.one _ p₁).ge.trans
    (ancestor ((after x₀.property (r₀ u a₀).property).mp (cl.stop _ p₁)) g)

theorem close (d : Grid f I Q₁ g m) (z : Focus f c y₀.val) (p₁ : a₀ ∈ E₀) :
    Kite.angle f false c (r₀ u a₀).val ≤ 10^40*theta f x₀.val := by
  have t := g.inside ((cl.below p₁).trans (contains ..)) (d.cells.mem _ (r₀ u a₀).property)
    (show regionAt g f x₀ y₀ ≤ leaf g f y₀.val from g.contains _ _) (d.cells.mem _ y₀.property)
  rw [radius d] at t
  rw [Kite.angle,z.pole_eq,←dist_eq_norm]
  linarith only [t,(sizes f (d.mem x₀.property)).2.1,tp f (d.mem x₀.property)]

variable (d : Pupil.Team s I b ε n m L₀ g Q₁ r a)
variable (t : Trial (Pupil.plan s I r a) o₀ E₀ M names L₁ ref r₀)
include d t

theorem above (p₁ : a₀ ∈ E₀) (l : w < u) :
    cube g f (r₀ w a₀).val ≤ regionAt g f x₀ y₀ := by
  have h := d.descend (r₀ w a₀).property (r₀ u a₀).property
    ((Rail.row t p₁ w).trans (Rail.row t p₁ u).symm) (t.later w u l _ p₁ _ p₁).le
  have b := (later (r₀ w a₀).property x₀.property).mp (cl.start w l _ p₁)
  have v := (after x₀.property (r₀ u a₀).property).mp (cl.stop _ p₁)
  have z := share (g:=g) (i:=(r₀ w a₀).val) le_rfl (v.trans b.le) h le_rfl
  refine z.le.trans (le_trans ?_ (cl.one _ p₁).le)
  exact g.nested _ (add_le_add_left b.le 32)

theorem earlier (p₁ : a₀ ∈ E₀) (p₂ : c₀ ∈ E₀) (l : w < v) (l' : v < u) :
    cube g f (r₀ w a₀).val ≤ cube g f (r₀ v c₀).val :=
  below_at (r₀ w a₀).property (r₀ v c₀).property
    (cl.above d t p₁ (l.trans l')) (cl.above d t p₂ l') (t.later _ _ l _ p₁ _ p₂).le

theorem cap (z : Focus f c y₀.val) (p₁ : a₀ ∈ E₀) (l : w < u) (e : Bool) :
    Kite.angle f e c (r₀ w a₀).val ≤ 10^42*theta f (r₀ w a₀).val := by
  have mi := (r₀ w a₀).property
  have h := d.grid.close mi y₀.property ((cl.above d t p₁ l).trans (g.contains _ _))
  have b : Kite.angle f false c (r₀ w a₀).val ≤ 10^40*theta f (r₀ w a₀).val := by
    rw [Kite.angle,z.pole_eq]
    exact h
  linarith only [b,change f (d.mem mi) e c,tp f (d.mem mi)]

end Cluster

end
end Voronoi.Tripod
