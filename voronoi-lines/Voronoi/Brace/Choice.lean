import Voronoi.Brace.Tools

/-!
# Enough precision to compare chords directly
-/

namespace Voronoi.Brace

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
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}

/-- The spatial error is charged to the row scale, even if the mark's
diameter is much larger. -/
def Wide (R W : ℝ) := 10^100*(10^80*R) ≤ accuracy*W

theorem Wide.free (v : Wide R K) (z : 0 < R) : 10^120*R ≤ K := by
  unfold Wide at v
  have t : 0 < K := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos (by norm_num) z)) v) accurate.le
  linarith only [v,z,mul_le_of_le_one_left t.le Tripod.unit]

theorem Wide.small (v : Wide R K) (p : 0 < R) (u : accuracy*K ≤ 10^40*B) :
    10^120*R ≤ B := by
  unfold Wide at v
  linarith only [p,v,u]

theorem Wide.tight (v : Wide R K) (p : 0 < R) : 10^100*R ≤ accuracy*K := by
  unfold Wide at v
  linarith only [v,p]

theorem wide (s : Scene f) (g₀ : Tools p) (mi : i ∈ S.M) (z : Zone)
    (r : R ≤ S.d i) (x : Pointer.width f z i ≤ 10^21*α) :
    Wide R (S.r i*α) := by
  have a : R ≤ Rim.size s i := r.trans (s.scale mi).le
  have h := mul_le_mul_of_nonneg_left
    ((Tripod.single s g₀.extra mi z).trans (mul_le_mul_of_nonneg_left x (S.positive_r _ mi).le))
    accurate.le
  rw [←mul_assoc,af] at h
  unfold Wide
  linarith only [h,a,Rim.positive s i]

theorem Wide.more (v : Wide R K) (w : K ≤ L) : Wide R L :=
  le_trans v (mul_le_mul_of_nonneg_left w accurate.le)

end
end Voronoi.Brace
