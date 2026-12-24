import Voronoi.Clasp.Direct

/-!
# Turning toward a common inner cap
-/

namespace Voronoi.Clasp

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

open Pitch Voyage
variable {hard hard' : Prop}

def sign (f : Model S p) (b c : Frame R3) (i : Finset S.label) :=
  sense (decide (0 ≤ Steering.coord b c.N - Steering.coord b (pole f false i)))

theorem unit (f : Model S p) (b c : Frame R3) (i : Finset S.label) :
    |sign f b c i| = 1 := sense_abs _

theorem turn (x : Good f i (ang f c i) K) (l : 100*Kite.angle f e c j ≤ ang f c i) :
    ang f c i ≤ 2*delta f e i j ∧ delta f e i j ≤ 2*ang f c i := by
  have t := Tripod.triangle' f e c i j
  constructor
  · linarith only [t,(away x e).1,x.low,x.pos,l]
  linarith only [Tripod.triangle f e c i j,(away x e).2,x.low,x.pos,l]

theorem steer (l : α ≤ 2*δ) (t : 99*δ ≤ 100*|A-B|)
    (a : 100*|A-C| ≤ α) (d : 100*|B-D| ≤ α)
    (s : |ε| = 1) (v : 0 ≤ ε*(C-D)) : 0 ≤ ε*(A-B) := by
  have y := abs_le.mp (show |A-C| ≤ α/100 by linarith only [a])
  have z := abs_le.mp (show |B-D| ≤ α/100 by linarith only [d])
  rcases Arena.signs s with rfl|rfl <;> rcases le_total A B with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at t
    linarith only [v,y.1,z.2,l,t]
  · linarith only [h]
  · linarith only [h]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at t
  linarith only [v,y.2,z.1,l,t]

end
end Voronoi.Clasp
