import Voronoi.Gauge.Rate

/-!
# Large allowances force a change of position
-/

namespace Voronoi.Gauge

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

def Covers (f : Model S p) (i j : Finset S.label) (K : ℝ) :=
  0 < K ∧ angle f i ≤ 10^5*delta f false i j*K ∧ angle f j ≤ 10^5*delta f false i j*K

theorem limits (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (c : Stations.Caps S b) (t : Covers f i j K) :
    allowance f i K ≤ 10^7*(f.len i+f.len j+dist (f.pos i) (f.pos j)) := by
  have x := mul_le_mul_of_nonneg_left t.2.1 (f.pl mi).le
  have y := mul_le_mul_of_nonneg_left t.2.2
    (add_nonneg (f.pl mj).le (dist_nonneg (x:=f.pos i) (y:=f.pos j)))
  have d : 0 < delta f false i j := by
    by_contra! h
    exact (not_lt_of_ge ((t.2.1).trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) t.1.le))) (ap f mi)
  have w : f.width i/K ≤ 10^6*(f.len i+f.len j+dist (f.pos i) (f.pos j)) := by
    apply (div_le_iff₀ t.1).mpr
    apply le_of_mul_le_mul_left _ d
    linarith only [x,y,transverse mi mj a c]
  unfold Pointer.allowance
  linarith only [w,f.pl mi,f.pl mj,dist_nonneg (x:=f.pos i) (y:=f.pos j)]

end
end Voronoi.Gauge
