import Voronoi.Vista.Bound
import Voronoi.Slabs.Local

/-!
# Station bounds on the labels of the trial
-/

namespace Voronoi.Rail

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

theorem written (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j) :
    Voyage.shift f e i j = Rim.station S x j i := by
  unfold Voyage.shift Rim.station Dial.point Pointer.site
  rw [←hx,←hy]

theorem on_line (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j) :
    dist (point f e j) (point f e i) = dist (S.Q j x) (S.Q i x) := by
  unfold Dial.point
  rw [←hx,←hy]

theorem reverse (S : Sample R3 χ) (x : S.label) (i j : Finset S.label) :
    Rim.station S x i j = -Rim.station S x j i := neg_sub .. |>.symm

theorem add (S : Sample R3 χ) (x : S.label) (i j k : Finset S.label) :
    Rim.station S x i j = Rim.station S x i k + Rim.station S x k j := by
  unfold Rim.station
  abel

theorem signed (S : Sample R3 χ) (x : S.label) (i j : Finset S.label) (y : |τ| = 1) :
    |τ*Rim.station S x i j| = dist (S.Q i x) (S.Q j x) := by
  rw [abs_mul,y,one_mul,Rim.station_abs]

theorem held (mi : i ∈ S.M) (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j)
    (w : Voyage.Held f e i j τ B hard) (g : 10^100*B ≤ S.d i) :
    τ*Rim.station S x j i ≤ S.d i/10^6 := by
  rw [←written hx hy]
  linarith only [w.1,g,S.positive_d _ mi]

end
end Voronoi.Rail
