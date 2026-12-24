import Voronoi.Ledge.Chart

/-!
# Angular rows reach a sufficiently small inner cap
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

def angular (s : Scene f) (b c : Frame R3) (ε : ℝ) (rep : Finset S.label → Finset S.label) :
    Setup f := ⟨b,c,ε,fun i => Merger.scale s (rep i),fun i => slope f i (ang f c i),
      Clasp.sign f b c⟩

theorem motion (d : Merger.Rows s I g U₀ rep) (mi : i ∈ I) (mj : j ∈ I)
    (o : rep i = rep j) (e : Bool) :
    dist (point f e i) (point f e j) ≤ 40*Merger.scale s (rep i) := by
  rw [dist_comm]
  have z : 0 < Merger.scale s (rep i) := (s.fine _).pos
  linarith only [z,d.move mj mi o.symm e]

namespace Second
variable (t : Brace.Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c)
include t

theorem arrival (i : Fin l₀) (h : a₀ ∈ E₀)
    (r : Voyage.Room (Pupil.plan s I rep t.a) e (r₀ y₁.cut a₀) z₀) :
    Voyage.Large s (ang f c (t.obs i a₀).val) z₀.val ∧
      100*Kite.angle f e c z₀.val ≤ ang f c (t.obs i a₀).val := by
  obtain ⟨a,y⟩ := t.cluster.arrival t.team t.focus h r
  have x := t.far i h
  have p := tp f (t.team.mem t.x₀.property)
  refine ⟨Tripod.far s t.tools.toTools (t.team.mem z₀.property) .stable ?_,?_⟩
  · change theta f z₀.val ≤ _
    linarith only [a,x,p]
  linarith only [x,y,p]

theorem entry (l : u₁ < v₁) (h : a₀ ∈ E₀) :
    (angular s b c ε rep).Entry (t.obs v₁ a₀).val := by
  have x := t.valid v₁ h
  have y := x.fixed
  have m := (t.obs v₁ a₀).property
  have a := t.table.reach h l
  rw [t.table.radius h u₁ v₁] at a
  exact ⟨y.good,(s.fine _).pos,(t.data.length m).le,a,x.space,
    t.team.aim.reads (by decide) _ m,ends y.mem (precise_ends y.mem y.here
      y.low y.top t.team.aim.caps (Clasp.unit ..))⟩

end Second

end
end Voronoi.Ledge
