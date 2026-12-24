import Voronoi.Reeds.Order

/-!
# Finding the increasing direction of the selected steps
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

structure View (s : Scene f) (I : Finset (Finset S.label)) (b : Frame R3)
    (ε : ℝ) (K₀ n m : ℕ) (q₂ : Finset S.label → ℕ) (S₀ : Finset S.label → ℝ)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (r₀ : Fin h → ι × ι → I) (M : ℕ)
    (c : Frame R3) : Prop where
  data : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀
  rows : Tines.Rows f E₀ L₁ r₀ q₂ M
  chart : Hinge.Chart f .middle b E₀ L₁ r₀ c
  ahead : Hinge.Ordered f .middle b E₀ r₀ true

theorem view (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀)
    (r : Tines.Rows f E₀ L₁ r₀ q₂ M) (y : Hinge.Chart f .middle b E₀ L₁ r₀ c)
    (g : E₀.Nonempty) (l : u < v) (z : v < w) :
    View s I b ε K₀ n m q₂ S₀ E₀ L₁ r₀ M c := by
  refine ⟨d,r,y,?_⟩
  rcases y.order with a|a
  · exact a
  obtain ⟨A,p⟩ := g
  have t := y.table false
  have back (i j : Fin h) (o : j < i) : Change f (r₀ i A).val (r₀ j A).val :=
    increase d (r₀ i A).property (r₀ j A).property (r.row p i j)
      (strict (d.mem (r₀ i A).property) (a (i:=i) (j:=j) o _ p _ p))
  exact (ordered (c:=c) (back w v z) (back v u l) (Pitch.gap t l p p)
    (Pitch.gap t z p p) (t.pos v _ p)).elim

end
end Voronoi.Reeds
