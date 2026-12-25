import Voronoi.Brace.Earlier

/-!
# The angular trial and the two reserved steps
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

structure Base (s : Scene f) (I : Finset (Finset S.label))
    (g : Canopy.Net R3) (U₀ : Finset S.label → g.Cell) (rep : Finset S.label → Finset S.label)
    (b : Frame R3) (ε : ℝ) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (r₀ : Fin h → ι × ι → I) (M : ℕ) (y₁ : Tripod.Picks l₀ h) (c : Frame R3) where
  n : ℕ
  m : ℕ
  L₀ : ℕ
  Q₁ : Finset S.label → R3
  a : Bool → Finset S.label → Tag g
  names : ι × ι → Tape.Row s (Finset S.label) (Tag g)
  ref : ι → I
  x₀ : I
  y₀ : I
  tools : Tools p
  space : Space m
  team : Pupil.Team s I b ε n m L₀ g Q₁ rep a
  chosen : Pupil.Chosen f I
  data : Merger.Rows s I g U₀ rep
  trial : Trial (Pupil.plan s I rep a) none E₀ M names L₁ ref r₀
  cluster : Tripod.Cluster g f E₀ r₀ y₁.cut x₀ y₀
  focus : Tripod.Focus f c y₀.val

namespace Base
variable (t : Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c)
include t

theorem rows : Tines.Rows f E₀ L₁ r₀ rep M := Tines.rows_of t.trial

theorem picks (i : Fin l₀) (h : a₀ ∈ E₀) :
    let X := (r₀ (y₁.left i) a₀).val
    let Y := (r₀ (y₁.right i) a₀).val
    let Z := (r₀ y₁.cut a₀).val
    (takeRight f Y Z → Draw s rep c X Y Y) ∧ (¬takeRight f Y Z → Draw s rep c X Y X) := by
  have x := (r₀ (y₁.left i) a₀).property
  have y := (r₀ (y₁.right i) a₀).property
  have l := t.trial.later _ _ (y₁.step i) _ h _ h
  have w := y₁.before i
  refine draw t.data t.team.toData t.chosen t.tools x y (t.rows.row h _ _)
    (t.rows.fixed h _ _) l (by linarith only [t.team.grid.next x y l,tp f (t.team.mem y)])
    (t.cluster.cap t.team t.trial t.focus h ((y₁.step i).trans w) false)
    (t.cluster.cap t.team t.trial t.focus h w false) ?_
  have u := t.team.grid.split t.x₀.property y ((Iris.later y t.x₀.property).mp
    (t.cluster.start _ w _ h))
  have p := tp f (t.team.mem t.x₀.property)
  have g := mul_le_mul_of_nonneg_right (Tripod.large.trans t.space.frame) p.le
  linarith only [p,u,g,t.cluster.close t.team.grid t.focus h]

end Base

end
end Voronoi.Brace
