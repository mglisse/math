import Voronoi.Rim.Entry

/-!
# Using one row to place the two outside tests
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

namespace Entry
variable (h : Entry s e b ε A B α i x y)
include h

theorem seen (a : dist (S.Q i x) O ≤ 10^6 * size s i)
    (l : ‖perp (S.L z) O‖ ≤ 10^6 * size s i) : Seen S b A B O x y z := by
  apply Arena.seen h.hit h.aim
  · linarith only [a,h.room,positive s i]
  · have t : dist (S.Q i y) (S.Q i x) ≤ S.d i := (S.s.mark _ h.mem).spread _ h.hit.right _ h.hit.left
    linarith only [t,a,h.room,h.span,positive s i,dist_triangle (S.Q i y) (S.Q i x) O]
  rw [dist_eq_norm]
  unfold perp at l
  linarith only [l,h.room,positive s i]

theorem local_seen (mj : j ∈ S.M) (z₀ : z ∈ j)
    (g : s.coarse i = s.coarse j) (d : dist (S.Q j z) O ≤ 10^5 * size s j) :
    Seen S b A B O x y z := by
  have v := same h.mem mj g h.hit.left z₀
  have r : size s i = size s j := congrArg Node.radius g
  rw [←r] at d
  apply h.seen (by linarith only [v,d,positive s i,dist_triangle (S.Q i x) (S.Q j z) O])
  have t := (Arena.closest (S.L z) O (S.X j)).trans d
  rw [←show dist ((S.L z).foot O) O = ‖perp (S.L z) O‖ from dist_eq_norm ..]
  linarith only [t,positive s i]

theorem base : (S.L x).foot (S.Q i x) = S.Q i x := (atMark h.mem h.hit.left).onLine

end Entry

def view (b : Frame R3) (A B : ℝ) (S : Sample R3 χ) (x y : S.label) :=
  Bearing.Regular b A B ((S.L y).u-(S.L x).u)

theorem before (g : Advice S b a₁ a₂ (origins S) G)
    (h : Entry s e b ε (a₁ u) (a₂ u) α i x y) (v : view b (a₁ u) (a₂ u) S x y) :
    signed ε G u x < signed ε G u y :=
  Bearing.before g h.sign_abs v h.cap h.axis (Bearing.cone h.aim)
    (by rw [real_inner_comm]; exact normal_orth ..) h.read_pos

end
end Voronoi.Rim
