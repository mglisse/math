import Voronoi.Rim.Three

/-!
# A common origin with different tolerances on the two outer rows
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

/-- The left outside row shares its cell with i. The right outside
row uses the cell of j, and may be much finer. -/
structure Origin (s : Scene f) (i j : Finset S.label) (x y : S.label) (O : R3) : Prop where
  mem : O ∈ origins S
  left : dist (S.Q i x) O ≤ 10^5*size s i
  right : dist (S.Q j x) O ≤ 10^5*size s j
  far : ‖perp (S.L y) O‖ ≤ 10^5*size s j

theorem Origin.seen (h : Origin s i j x y O) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (u : x ∈ i) (v : x ∈ j)
    (left : Entry s e b ε A B α k z y) (r : Entry s e b ε A B β l x w)
    (c : s.coarse k = s.coarse i) (d : s.coarse l = s.coarse j) :
    Seen S b A B O z y x ∧ Seen S b A B O x w y := by
  refine ⟨left.local_seen mi u c h.left,?_⟩
  have t := same r.mem mj d r.hit.left v
  have a : size s l = size s j := congrArg Node.radius d
  have p := h.right
  have q := h.far
  rw [←a] at p q
  exact r.seen (O:=O) (by linarith only [p,t,dist_triangle (S.Q l x) (S.Q j x) O,positive s l]) (by linarith only [q,r.span,S.positive_d _ r.mem])

theorem origin (a : Entry s e b ε A B α i x y) (c : size s i ≤ size s j)
    (l : dist (S.Q i x) (S.Q j x) ≤ 90*size s j) : Origin s i j x y (S.Q i x) := by
  refine ⟨Arena.origin a.mem x,?_,?_,?_⟩
  · rw [dist_self]
    linarith only [positive s i]
  · rw [dist_comm]
    linarith only [l,positive s j]
  have z : ‖perp (S.L y) (S.Q i x)‖ ≤ S.d i := a.long.dist
  linarith only [z,a.span,c,positive s j]

end
end Voronoi.Rim
