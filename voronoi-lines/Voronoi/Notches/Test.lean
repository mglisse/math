import Voronoi.Notches.Threshold

/-!
# The two-line test with the larger angular budget
-/

namespace Voronoi.Notches

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}

theorem ready (mi : i ∈ S.M) (x : Uses f zone i) (h : zone ≠ .low)
    (thin : Thin f margin i) :
    Passes.Ready S f.a f.t i (f.R.x i) (f.R.y i) (budget f zone i) := by
  have b := Bend.ready mi (Pointer.big mi x h)
  refine ⟨b.hit,b.thin,b.same,b.small,b.width,?_,limit mi x h,leave mi x h⟩
  rw [(f.chord mi).first]
  exact cost mi x h thin

structure Close (f : Model S p) (zone : Zone) (i j : Finset S.label) : Prop
    extends Bend.Both f i j where
  bound : Passes.Ready S f.a f.t i (f.R.x i) (f.R.y i) (budget f zone i)
  turn : 100000 * S.r i * delta f false i j ≤ budget f zone i

namespace Close
variable (c : Close f zone i j)
include c

theorem clear : Interior.Clear S i j (f.R.x i) (f.R.y i) := by
  apply Passes.see c.bound (Bend.match_ready c.later c.second c.pair) (f.tiny_angle c.mem)
  rw [Bend.match_angle c.pair]
  exact c.turn

theorem order : Guard.band S j ≤ Guard.band S i := by
  have x := c.clear.order f.measured c.bound.thin c.bound.same (by
    rw [Bend.match_angle c.pair]
    exact c.turn.trans c.bound.limit)
  by_contra! h
  linarith only [x,Dial.band f c.mem c.later h,S.positive_r _ c.mem]

theorem near (l : S.r j ≤ 2*S.r i) (e) :
    10000 * dist (point f e j) (point f e i) ≤ S.d i := by
  rw [Dial.point,Dial.point,←Dial.common c.pair,dist_eq_norm]
  cases e
  · exact (c.clear.close l).1
  exact (c.clear.close l).2

end Close

end
end Voronoi.Notches
