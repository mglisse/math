import Voronoi.Interior.Band

/-!
# Turning a short pair observed at the opposite end of the radius range
-/

namespace Voronoi.Views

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

/-- The angular estimate is relative to the rate at i. The error in the
station estimate can be measured with the smaller width at j instead. -/
theorem move_other (f : Interior.Seen S i j x y) :
    ‖S.Q j x-S.Q i x‖ * length S j x y ≤
        16*((length S i x y + length S j x y)*length S j x y +
             size S j x y * (S.r j * angle S i j x)) := by
  have g : ‖S.Q j x-S.Q i x‖ * rate S j x y ≤
      16*((length S i x y + length S j x y)*rate S j x y+size S j x y*angle S i j x) := by
    have b : 0 ≤ length S j x y * rate S j x y + size S j x y * angle S i j x :=
      add_nonneg (mul_pos (length_pos f.sight) (rate_pos f.sight)).le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    apply le_of_mul_le_mul_right _ (rate_pos f.anchor)
    linarith only [mul_le_mul_of_nonneg_right
        (Offsets.compare f.anchor f.sight f.thin f.narrow) (rate_pos f.sight).le,
      mul_le_mul_of_nonneg_right f.upper b,
      mul_nonneg b (rate_pos f.anchor).le,
      mul_pos (mul_pos (length_pos f.anchor) (rate_pos f.sight)) (rate_pos f.anchor)]
  have w := mul_le_mul_of_nonneg_left g (S.positive_r _ f.sight.mem).le
  rw [mul_left_comm,rate_mul f.sight, mul_left_comm (S.r j) 16,mul_add (S.r j),
    mul_left_comm (S.r j) (_+_),rate_mul f.sight,mul_left_comm (S.r j)] at w
  exact w

theorem lengths_other (f : Interior.Seen S i j x y) :
    S.r j*length S i x y ≤ 3*S.r i*length S j x y := by
  rw [← rate_mul f.anchor,← rate_mul f.sight]
  linarith only [mul_le_mul_of_nonneg_left f.lower
    (mul_pos (S.positive_r _ f.anchor.mem) (S.positive_r _ f.sight.mem)).le]

/-- At the smaller radius j we do not need an angle estimate relative to
the direction gap at j. The observation i supplies this information. -/
theorem force (f : Interior.Seen S i j x y)
    (g : Measurements S a t) (thin : 100*a j ≤ 1)
    (same : ∀ z ∈ j, ‖(S.L z).u-(S.L x).u‖ ≤ 1/2)
    (small : 10^8*length S j x y ≤ S.d j)
    (room : 10^8*size S j x y*t j ≤ S.d j*length S j x y)
    (more : 1000*S.r j ≤ S.r i) :
    t j < 100000*S.r j*angle S i j x := by
  by_contra! h
  have r := S.positive_r _ f.anchor.mem
  have q := S.positive_r _ f.sight.mem
  have d₀ := S.positive_d _ f.sight.mem
  have m := move_other f
  have v := Offsets.fly g f.sight.mem f.sight.left f.anchor.mem f.anchor.left thin same more
    (by rw [ShortPairs.angle,norm_sub_rev]; exact h)
  rw [norm_sub_rev] at v
  have w : 0 ≤ size S j x y := norm_nonneg _
  have p := mul_le_mul_of_nonneg_left h w
  have b : 10^6 * ‖S.Q j x-S.Q i x‖ ≤ S.d j + 16000000*length S i x y := by
    apply le_of_mul_le_mul_right _ (length_pos f.sight)
    linarith only [m,p,room,mul_le_mul_of_nonneg_right small (length_pos f.sight).le,
      mul_pos d₀ (length_pos f.sight)]
  linarith only [v,mul_le_mul_of_nonneg_left b q.le,lengths_other f,
    mul_le_mul_of_nonneg_right more d₀.le,mul_le_mul_of_nonneg_left small r.le,mul_pos q d₀]

end
end Voronoi.Views
