import Voronoi.Opposite.Turn
import Voronoi.Loans.Compare

/-!
# Two views of one short chord
-/

namespace Voronoi.Echoes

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
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs

/-- Hold both lines fixed. The length divided by their direction gap
measures the angular error times the radius. -/
theorem readings (f : S.Hit i x y) (g : S.Hit j x y)
    (narrow : Chords.slope S x y ≤ 1) (cap : angle S i j x ≤ 1)
    (l : length S i x y ≤ Chords.slope S x y * A)
    (h : length S j x y ≤ Chords.slope S x y * B) :
    S.r i * S.r j * angle S i j x ≤ 16 * (S.r j * A + S.r i * B) := by
  have r := S.positive_r _ f.mem
  have s := S.positive_r _ g.mem
  have u := ((slope_size f.mem x y).1.trans l)
  have v := ((slope_size g.mem x y).1.trans h)
  have z := Opposite.axes f g.mem g.left narrow cap
  have pa := pos_of_mul_pos_right ((length_pos f).trans_le l) (Chords.slope_nonneg S x y)
  apply le_of_mul_le_mul_left _ (pos_of_mul_pos_left ((length_pos f).trans_le l) pa.le)
  linarith only [mul_le_mul_of_nonneg_right z (mul_pos r s).le,
    mul_le_mul_of_nonneg_left u s.le,mul_le_mul_of_nonneg_left v r.le]

theorem same_band (f : S.Hit i x y) (g : S.Hit j x y)
    (narrow : Chords.slope S x y ≤ 1) (cap : angle S i j x ≤ 1)
    (l : length S i x y ≤ Chords.slope S x y * A)
    (h : length S j x y ≤ Chords.slope S x y * A)
    (close : S.r i ≤ 2*S.r j) :
    S.r i * angle S i j x ≤ 48 * A := by
  have m := readings f g narrow cap l h
  have p := pos_of_mul_pos_right ((length_pos f).trans_le l) (Chords.slope_nonneg S x y)
  apply le_of_mul_le_mul_left _ (S.positive_r _ g.mem)
  linarith only [m,mul_le_mul_of_nonneg_right close p.le]

/-- At small motion a change of radius band forces the new diameter
above the old pressure even with the radius ratio as a factor. -/
theorem different_band (f : S.Hit i x y) (g : S.Hit j x y)
    (narrow : Chords.slope S x y ≤ 1) (cap : angle S i j x ≤ 1)
    (l : length S i x y ≤ Chords.slope S x y * (c*S.d i))
    (h : length S j x y ≤ Chords.slope S x y * (c*S.d j))
    (small : 2000*c ≤ 1) (cover : S.d i ≤ t i)
    (sign : Strides.Predicts S b t i x e)
    (shift : 10*‖S.Q j x-S.Q i x‖ ≤ S.d i)
    (later : 10^6 * S.r i ≤ S.r j) :
    Turn S i j x (Angular.axes b e) (t i) ∧ S.r j * t i ≤ 2000*c*S.r i*S.d j := by
  have m := readings f g narrow cap l h
  have u := sign.close f.mem f.left _ g.mem g.left shift (.inl (by linarith only [later]))
  refine ⟨u,?_⟩
  have z := S.positive_r _ g.mem
  have lim : 2000*c*S.d i ≤ t i := (mul_le_of_le_one_left
    (S.positive_d _ f.mem).le small).trans cover
  have e₁ := mul_le_mul_of_nonneg_left u.amount z.le
  unfold ShortPairs.angle at m
  linarith only [m,e₁,mul_le_mul_of_nonneg_left lim z.le,
    mul_pos z ((S.positive_d _ f.mem).trans_le cover)]

end
end Voronoi.Echoes
