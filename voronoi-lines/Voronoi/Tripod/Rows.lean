import Voronoi.Tripod.Colors

/-!
# Order convexity identifies the long row from its physical labels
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
variable {names : ι × ι → Tape.Row s β₁ (Iris.Tag g)}
variable {j₂ j₃ : Fin h} {B₀ : ℕ}

namespace Cluster
variable (cl : Cluster g f E₀ r₀ u x₀ y₀)
variable (d : Pupil.Team s I b ε n m L₀ g Q₁ r a)
variable (t : Trial (Pupil.plan s I r a) (some e) E₀ M names L₁ ref r₀)
include cl d t

theorem named (l : w < v) (l' : v < u) : Kite.Named s E₀ L₁ names r₀ := by
  intro i j A p C q x y z
  have b : f.R.long e (r₀ w A).val = f.R.long e (r₀ v C).val :=
    (Rail.pair t p w).trans ((Prod.ext x y).trans (Rail.pair t q v).symm)
  have f₁ := (Rail.cell t p p rfl w i).trans (z.trans (Rail.cell t q q rfl j v))
  obtain ⟨b₁,b₂,b₃⟩ := Pupil.long.mp ((Rail.row t p w).trans (Rail.row t p u).symm)
  rw [←Rail.row t p w,←Rail.row t q v]
  exact Pupil.long.mpr ⟨b,f₁,(d.long e).between (r₀ w A).property (r₀ v C).property
    (r₀ u A).property (Prod.ext b f₁) (Prod.ext b₁ b₂) b₃
    (cl.earlier d t p q l l') ((cl.above d t q l').trans (cl.below p))⟩

theorem turn (g₀ : Tools p) (z : Focus f c y₀.val) (p₁ : a₀ ∈ E₀) (l : w < v) (l' : v < u) :
    Turn s c e (r₀ w a₀).val (r₀ v a₀).val := by
  obtain ⟨y,h,_⟩ := Pupil.long.mp ((Rail.row t p₁ w).trans (Rail.row t p₁ v).symm)
  exact Tripod.turn d g₀ (r₀ w a₀).property (r₀ v a₀).property y h
    (t.later w v l _ p₁ _ p₁) (cl.cap d t z p₁ (l.trans l') e) (cl.cap d t z p₁ l' e)

theorem tilt (g₀ : Tools p) (z : Focus f c y₀.val) (gap : Space m)
    (p₁ : a₀ ∈ E₀) (p₂ : c₀ ∈ E₀) (l : w < v) (l' : v < u) (x : S.label)
    (mx : x ∈ (r₀ u c₀).val) : Vane.Tilt c (S.L x) (Kite.angle f e c (r₀ w a₀).val) := by
  have h := cl.turn d t g₀ z p₁ l l'
  apply z.tilt g₀ (d.mem (r₀ u c₀).property) mx .stable
  apply h.tilt d.grid gap (r₀ v a₀).property x₀.property (cl.start _ l' _ p₁)
  have a := d.grid.within x₀.property (r₀ u c₀).property (cl.stop _ p₂)
  change theta f (r₀ u c₀).val + _ ≤ _
  linarith only [a,cl.close d.grid z p₂,tp f (d.mem x₀.property)]

end Cluster

end
end Voronoi.Tripod
