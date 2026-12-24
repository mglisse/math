import Voronoi.Pitch.Separation

/-!
# A reserved angle controls the location of shorter chords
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

theorem Fixed.amount (x : Fixed f i α) :
    allowance f i (slope f i α)*angle f i =
      f.len i*angle f i+(2*α)*f.width i := by
  rw [Pointer.allowance,add_mul,←x.identity,mul_comm (2*α) (f.width i),
    ←mul_assoc (f.width i / slope f i α),div_mul_cancel₀ _ x.good.scale.ne']

theorem Fixed.travel (x : Fixed f i (ang f c i)) (mj : j ∈ S.M) (z : Bend.Big f j)
    (a : f.R.short i = f.R.short j) (t : ang f c j ≤ ang f c i) :
    dist (f.pos i) (f.pos j) ≤ 12*allowance f i (slope f i (ang f c i))+4*f.len j := by
  have v : delta f false i j ≤ 2*ang f c i := by
    have d : delta f false i j ≤ ang f c i + ang f c j := Tripod.triangle ..
    linarith only [t,d]
  have u := Gauge.travel x.mem mj a z false
  change dist (f.pos i) (f.pos j)*angle f j ≤ _ at u
  apply le_of_mul_le_mul_right _ (ap f mj)
  linarith only [u,x.amount,mul_le_mul_of_nonneg_right v (nw f x.mem),
    mul_le_mul_of_nonneg_left (x.compare mj a v) x.good.cost.le]

end
end Voronoi.Pitch
