import Voronoi.Rim.Visits

/-!
# Three observations at one near vertex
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

def station (S : Sample R3 χ) (x : S.label) (i j : Finset S.label) :=
  (S.L x).station (S.Q i x) - (S.L x).station (S.Q j x)

theorem station_abs (S : Sample R3 χ) (x : S.label) (i j : Finset S.label) :
    |station S x i j| = dist (S.Q i x) (S.Q j x) := by
  rw [dist_eq_norm,Travel.travel S j i x,norm_smul,Real.norm_eq_abs,(S.L x).unit,mul_one]
  simp only [station,Travel.step,Sample.Q,Site.foot,Site.station_at]

structure Bracket (s : Scene f) (e : Bool) (b : Frame R3) (ε : ℝ)
    (a₁ a₂ : Fin n → ℝ) (u v t₀ : Fin n) (α β γ : ℝ)
    (i j k : Finset S.label) (x y z : S.label) : Prop where
  times : u < v ∧ v < t₀
  outer : Entry s e b ε (a₁ u) (a₂ u) α j x z
  middle : Entry s e b ε (a₁ v) (a₂ v) β i x y
  inner : Entry s e b ε (a₁ t₀) (a₂ t₀) γ k x z
  same : s.coarse j = s.coarse k
  scale : size s j < size s i
  close : dist (S.Q i x) (S.Q j x) ≤ 90 * size s i
  side : -(ε*station S x i j) ≤ S.d i/1000+100*size s j

namespace Bracket
variable (h : Bracket s e b ε a₁ a₂ u v t₀ α β γ i j k x y z)
include h

theorem fit (g : Axial.Windows patternFormat a₁ a₂)
    (w : Lever.Compare (atMark h.middle.mem h.middle.hit.left) (S.L y) (S.L z) ε β) :
    S.d i ≤ 8000 * size s j ∧ ‖perp (S.L y) (S.Q j x)‖ ≤ 9000 * size s j := by
  let A := atMark h.middle.mem h.middle.hit.left
  let E := atMark h.outer.mem h.outer.hit.left
  let F := atMark h.inner.mem h.inner.hit.left
  have t := Lever.test (A:=A) (E:=E) (F:=F) g h.outer.cap
    h.outer.aim h.middle.aim h.inner.aim h.times.1 h.times.2
  have q : size s j = size s k := congrArg Node.radius h.same
  apply w.fit h.middle.long h.outer.long h.inner.long t h.middle.aim.pos
    h.outer.span (h.inner.span.trans_eq q.symm) _ _ h.side
    (at_safe h.middle.mem h.middle.hit.left z)
  · change ‖S.Q k x - S.Q j x‖ ≤ _
    rw [←dist_eq_norm,dist_comm]
    linarith only [Rim.same h.outer.mem h.inner.mem h.same h.outer.hit.left h.inner.hit.left,
      positive s j]
  · change 400*|station S x i j| ≤ S.r i*β
    rw [station_abs]
    linarith only [h.close,h.middle.high,positive s i]

end Bracket

end
end Voronoi.Rim
