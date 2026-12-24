import Voronoi.Midpoints.Track
import Voronoi.Annular.Move

/-!
# Two late visits to a short chord
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}

/-- The selected upper end is between the width and the diameter.
Lengths of short chords may be arbitrarily small. -/
structure Row (S : Sample R3 χ) (a w : Finset S.label → ℝ) (O : R3)
    (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  thin : length S i x y ≤ a i*S.d i
  low : a i*S.d i ≤ w i
  high : w i ≤ S.d i
  size : S.d i * length S i x y ≤ (w i)^2
  box : ∀ z, z = x ∨ z = y → dist (S.Q i z) O ≤ 2*length S i x y

theorem Row.growth (p : Row S a w O i x y) (l : H ≤ length S i x y)
    (m : w i ≤ R*H) (d : 0 < H) : S.d i ≤ R^2*H := by
  have v := S.positive_d _ p.hit.mem
  have q : 0 < w i := (length_pos p.hit).trans_le (p.thin.trans p.low)
  apply le_of_mul_le_mul_right _ d
  linarith only [mul_le_mul_of_nonneg_left l v.le,p.size,pow_le_pow_left₀ q.le m 2]

theorem Row.view (p : Row S a w O i x y) (l : H ≤ length S i x y)
    (m : w i ≤ R*H) (d : 0 < H) :
    View S a i x y (100*R^2*H) (100*R^2) := by
  refine ⟨p.hit,?_,mul_le_mul_of_nonneg_left (l.trans p.thin) (by positivity),
    mul_le_mul_of_nonneg_left l (by positivity)⟩
  linarith only [p.growth l m d,S.positive_d _ p.hit.mem]

theorem Row.near (p : Row S a w O i x y) (q : Row S a w O j x y)
    (m : S.d i ≤ D) (n : S.d j ≤ D) (h : z = x ∨ z = y) :
    dist (S.Q i z) (S.Q j z) ≤ 4*D := by
  have u := dist_triangle (S.Q i z) O (S.Q j z)
  rw [dist_comm O] at u
  linarith only [u,p.box _ h,q.box _ h,p.thin,p.low,p.high,q.thin,q.low,q.high,m,n]

end
end Voronoi.Leaps
