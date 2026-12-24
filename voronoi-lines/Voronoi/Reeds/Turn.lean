import Voronoi.Reeds.Range

/-!
# After one spare step every angle measures the scalar reading
-/

namespace Voronoi.Reeds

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
open Pitch
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {names : ι × ι → Tape.Row s ℕ Unit}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {v₁ v₂ v₃ : Fin h}

namespace View
variable (t : View s I b ε K₀ n m q₂ S₀ E₀ L₁ r₀ M c)
include t

theorem ordered (l : u < v) (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) :
    stamp f .middle b (r₀ u a₀).val < stamp f .middle b (r₀ v c₀).val :=
  strict (t.data.mem (r₀ u a₀).property) (t.ahead (i:=u) (j:=v) l _ p _ q)

theorem gap (l : u < v) (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) :
    10^9*ang f c (r₀ u a₀).val ≤ ang f c (r₀ v c₀).val :=
  Pitch.gap (t.chart.table false) l p q

theorem range (l : u < v) (p : a₀ ∈ E₀) :
    ScalarRange f (r₀ v a₀).val (ang f c (r₀ v a₀).val) := by
  have x := r₀ u a₀ |>.property
  have y := r₀ v a₀ |>.property
  have w := t.rows.row p u v
  have a := increase t.data x y w (t.ordered l p p)
  apply Pitch.scale (t.data.mem x) (t.data.mem y) w t.data.aim.caps a.low
  · linarith only [a.up,np f (t.data.mem x)]
  have g : 0 < ang f c (r₀ u a₀).val := (t.chart.table false).pos u _ p
  linarith only [t.gap l p p,g]

theorem good (l : u < v) (p : a₀ ∈ E₀) :
    Good f (r₀ v a₀).val (ang f c (r₀ v a₀).val) (f.sigma (r₀ v a₀).val) :=
  Pitch.scalar (t.data.mem (r₀ v a₀).property) (t.data.here _ (r₀ v a₀).property) (t.range l p)

end View

end
end Voronoi.Reeds
