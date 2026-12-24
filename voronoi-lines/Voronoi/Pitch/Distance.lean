import Voronoi.Pitch.Cover

/-!
# Short readings at a neighboring observation
-/

namespace Voronoi.Pitch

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

/-- Also usable when the direction in the second reading is bounded by an order. -/
theorem reading_bound (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.atEnd e i = f.R.atEnd e j) :
    |Voronoi.Watch.read (pole f e j) (Pointer.site f (!e) i)| ≤
      angle f i + delta f e i j*f.sigma i := by
  have t := Steering.delta (ball f e mi) (Pointer.later f e mj a) (Pointer.site f (!e) i)
  rw [partner,later_pole,later_turn] at t
  have v := (abs_abs_sub_abs_le ..).trans t
  have u := Pointer.upper f mi e
  change |Voronoi.Watch.read (ball f e mi).n (Pointer.site f (!e) i)| ≤ angle f i at u
  linarith only [(abs_le.mp v).2,u]

def Compared (f : Model S p) (e : Bool) (i j : Finset S.label) :=
  angle f j ≤ 2*(angle f i+delta f e i j*f.sigma i)

theorem compared (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (a : f.R.short i = f.R.short j) (e : Bool) : Compared f e i j :=
  diff x.mem y.mem a y.big e

theorem at_most (x : Good f i (ang f c i) K)
    (w : Compared f e i j) (v : delta f e i j ≤ 2*ang f c i) :
    angle f j ≤ 200*angle f i := by
  unfold Compared at w
  linarith only [x.near,w,mul_le_mul_of_nonneg_right v (f.ps x.mem).le,ap f x.mem]

end
end Voronoi.Pitch
