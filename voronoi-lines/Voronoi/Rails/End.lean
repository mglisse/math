import Voronoi.Rails.Indices
import Voronoi.Tilted.Path
import Voronoi.Rungs.Count
import Voronoi.Stretch.Four

/-!
# A very thin short chord and its support at a spatial cell
-/

namespace Voronoi.Rails

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ℝ} {Y₀ Y₁ : R3}
open Powers

/-- Only the length, the overall width and a very small upper bound
on the transverse width of this chord enter the scale comparisons. -/
structure Thin (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) (A : ℝ) : Prop where
  hit : S.Hit i x y
  short : ShortAt S i x y
  big : 10^50 ≤ A
  pa : 0 < a i
  pt : 0 < t i
  eq : S.d i = t i*a i
  broad : 1 ≤ A*a i
  real : S.d i ≤ A*length S i x y
  aligned : ‖(S.L x).u-(S.L y).u‖ ≤ 1
  thin : A^100*width S i x y ≤ S.d i

structure Seen (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) (A : ℝ) (O : R3) (ρ : ℝ) : Prop
    extends Thin S a t i x y A where
  atCell : Tilted.Located S t O ρ i

namespace Thin
variable (p : Thin S a t i x y A)
include p

theorem rev : Thin S a t i y x A := by
  refine ⟨p.hit.symm,swap p.short,p.big,p.pa,p.pt,p.eq,p.broad,?_,?_,?_⟩
  · rw [length_comm]; exact p.real
  · rw [norm_sub_rev]; exact p.aligned
  · rw [width,max_comm]; exact p.thin

theorem one : 1 ≤ A := le_trans (by norm_num) p.big
theorem pos : 0 < A := zero_lt_one.trans_le p.one
theorem pd : 0 < S.d i := S.positive_d _ p.hit.mem
theorem pr : 0 < S.r i := S.positive_r _ p.hit.mem
theorem pl : 0 < length S i x y := length_pos p.hit
theorem ph : 0 < a i*S.d i := mul_pos p.pa p.pd

theorem to_time : ScaleLe A 1 (t i) (S.d i) := by
  apply ScaleLe.start
  rw [p.eq,mul_left_comm]
  exact le_mul_of_one_le_right p.pt.le p.broad

theorem to_chord : ScaleLe A 1 (S.d i) (length S i x y) :=
  ScaleLe.start p.real

theorem to_width : ScaleLe A 1 (S.d i) (a i*S.d i) := by
  apply ScaleLe.start
  rw [← mul_assoc]
  exact le_mul_of_one_le_left p.pd.le p.broad

end Thin

namespace Seen
variable (p : Seen S a t i x y A O ρ)
include p

theorem rev : Seen S a t i y x A O ρ := ⟨p.toThin.rev,p.atCell⟩

theorem near : dist O (S.Q i x) ≤ 50*ρ := p.atCell.close ⟨_,p.hit,p.short⟩

theorem span : length S i x y ≤ 100*ρ := by
  rw [length,← dist_eq_norm]
  linarith only [p.near,p.rev.near,dist_triangle_left (S.Q i y) (S.Q i x) O]

theorem down : ScaleLe A 2 (S.d i) ρ :=
  p.to_chord.trans p.pos.le (ScaleLe.start (p.span.trans (mul_le_mul_of_nonneg_right
    (le_trans (by norm_num) p.big) p.atCell.pos.le)))

theorem up : ScaleLe A 2 ρ (S.d i) :=
  (ScaleLe.start (p.atCell.large.trans (mul_le_mul_of_nonneg_right
    (le_trans (by norm_num) p.big) p.pt.le))).trans p.pos.le p.to_time

theorem reach : ScaleLe A 3 ρ (length S i x y) := p.up.trans p.pos.le p.to_chord
theorem wide : ScaleLe A 3 ρ (a i*S.d i) := p.up.trans p.pos.le p.to_width

end Seen

end
end Voronoi.Rails
