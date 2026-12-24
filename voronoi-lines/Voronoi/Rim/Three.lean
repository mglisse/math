import Voronoi.Rim.Bracket

/-!
# The ordered comparison and the repeated-label case
-/

namespace Voronoi.Rim

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T W K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}

theorem unique (h : Bracket s e b ε a₁ a₂ u v t₀ α β γ i j k x y y)
    (g : Axial.Windows patternFormat a₁ a₂)
    (r : view b (a₁ v) (a₂ v) S x y) : False := by
  have a := h.middle
  have t := Lever.measured (A:=atMark a.mem a.hit.left) a.cap a.axis a.aim r
  have c := Lever.compare_same a.long (Lever.close a.cap a.axis) t
  have d := (h.fit g c).1
  have l := near a.mem h.outer.mem a.hit.left h.outer.hit.left h.scale.le h.close
  have q := scale a.mem h.outer.mem (a.pair.trans h.outer.pair.symm) h.scale.le l d
  exact h.scale.ne (congrArg Node.radius q.symm)

theorem ordered (h : Bracket s e b ε a₁ a₂ u v t₀ α β γ i j k x y z)
    (g : Advice S b a₁ a₂ (origins S) G) (r : Framed b (a₁ v) (S.L z))
    (p : view b (a₁ v) (a₂ v) S x y)
    (q : view b (a₁ v) (a₂ v) S x z)
    (t : view b (a₁ v) (a₂ v) S y z)
    (l : signed ε G v y ≤ signed ε G v z) :
    ‖perp (S.L y) (S.Q j x)‖ ≤ 9000*size s j := by
  have a := h.middle
  exact (h.fit g.windows (Lever.ordered g a.long a.aim a.cap a.axis r p q t l)).2

end
end Voronoi.Rim
