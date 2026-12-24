import Voronoi.Zoom.Turn
import Voronoi.Offsets.Travel

/-!
# A turn much smaller than the length divided by direction gap
-/

namespace Voronoi.Interior

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

/-- Look from the anchor i to j. We have an angular estimate at i.
There is no bound on the other radius. -/
structure Seen (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) : Prop where
  anchor : S.Hit i x y
  sight : S.Hit j x y
  thin : 10*size S i x y ≤ length S i x y
  other : 10*size S j x y ≤ length S j x y
  narrow : Chords.slope S x y ≤ 1/2
  small : 100*Chords.slope S x y*angle S i j x ≤ rate S i x y

namespace Seen

variable (f : Seen S i j x y)
include f

theorem upper : rate S j x y ≤ 3*rate S i x y := by
  linarith only [Zoom.rates f.anchor f.sight f.other,f.small,rate_pos f.anchor]

theorem lower : rate S i x y ≤ 3*rate S j x y := by
  have b := Zoom.rates f.sight f.anchor f.thin
  rw [ShortPairs.angle,norm_sub_rev (normal S j x),← ShortPairs.angle] at b
  linarith only [b,f.small,rate_pos f.anchor]

theorem length_ratio : S.r i*length S j x y ≤ 3*S.r j*length S i x y := by
  rw [← rate_mul f.anchor,← rate_mul f.sight]
  linarith only [mul_le_mul_of_nonneg_left f.upper
    (mul_pos (S.positive_r _ f.anchor.mem) (S.positive_r _ f.sight.mem)).le]

theorem move :
    ‖S.Q j x-S.Q i x‖ * length S i x y ≤
        16*((length S i x y + length S j x y)*length S i x y +
             size S i x y * (S.r i * angle S i j x)) := by
  have p := mul_le_mul_of_nonneg_left f.upper (length_pos f.sight).le
  have q := mul_le_mul_of_nonneg_right f.small (norm_nonneg (S.Q j x-S.Q i x))
  have b := size_shift S i j x y
  rw [norm_sub_rev (S.Q i x)] at b
  have h : 0 ≤ angle S i j x := norm_nonneg _
  have g : ‖S.Q j x-S.Q i x‖ * rate S i x y ≤
      16*((length S i x y + length S j x y)*rate S i x y+size S i x y*angle S i j x) := by
    linarith only [Offsets.compare f.anchor f.sight f.thin f.narrow,
      p,q,mul_le_mul_of_nonneg_right b h,
      mul_pos (length_pos f.anchor) (rate_pos f.anchor),
      mul_nonneg (show 0 ≤ size S i x y from norm_nonneg _) h,
      mul_pos (length_pos f.sight) (rate_pos f.anchor)]
  have w := mul_le_mul_of_nonneg_left g (S.positive_r _ f.anchor.mem).le
  rw [mul_left_comm,rate_mul f.anchor, mul_left_comm (S.r i) 16,mul_add (S.r i),
    mul_left_comm (S.r i) (_+_),rate_mul f.anchor,mul_left_comm (S.r i)] at w
  exact w

end Seen

end
end Voronoi.Interior
