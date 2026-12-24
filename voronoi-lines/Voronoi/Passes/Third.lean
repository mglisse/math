import Voronoi.Passes.Lower

/-!
# A large displacement excludes any subsequent repetition
-/

namespace Voronoi.Passes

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

/-- With i the second observation and j the first, the small angular
change at i leaves two possibilities. Either the contact stays close
at the scale of j, or the transverse width at j is bounded below. -/
theorem broad (f : Interior.Seen S i j x y)
    (tiny : 10^6*(length S i x y+length S j x y) ≤ S.d j)
    (far : S.d j ≤ 100*‖S.Q j x-S.Q i x‖)
    (turn : S.r i*angle S i j x ≤ B) :
    S.d j*length S j x y*S.r i ≤ 3200*size S j x y*B*S.r j ∧
    S.d j*length S i x y ≤ 10^4*size S j x y*B := by
  have r := S.positive_r _ f.anchor.mem
  have q := S.positive_r _ f.sight.mem
  have d₀ := S.positive_d _ f.sight.mem
  have p := length_pos f.sight
  have w : 0 ≤ size S j x y := norm_nonneg _
  have g : S.d j*length S j x y ≤ 3200*size S j x y*(S.r j*angle S i j x) := by
    linarith only [Views.move_other f,mul_le_mul_of_nonneg_right tiny p.le,
      mul_le_mul_of_nonneg_right far p.le,mul_pos d₀ p]
  have z : S.d j*length S j x y*S.r i ≤ 3200*size S j x y*B*S.r j := by
    linarith only [mul_le_mul_of_nonneg_right g r.le,
      mul_le_mul_of_nonneg_left turn (mul_nonneg w q.le)]
  refine ⟨z,le_of_mul_le_mul_right ?_ q⟩
  linarith only [z,mul_le_mul_of_nonneg_left (Views.lengths_other f) d₀.le,
    mul_pos (mul_pos d₀ p) r]

/-- Every third observation in the same ball gives nearly the same
direction at the second, even when the third radius is unrelated. -/
theorem third (f : Interior.Seen S i j x y)
    (h : Zoom.Fits S j x y O s) (k₀ : Zoom.Fits S k x y O s)
    (narrow : 10*size S k x y ≤ length S k x y)
    (cap : angle S j k x ≤ 1) (room : S.d j ≤ s)
    (tiny : 10^6*(length S i x y+length S j x y) ≤ S.d j)
    (far : S.d j ≤ 100*‖S.Q j x-S.Q i x‖)
    (turn : S.r i*angle S i j x ≤ B)
    (small : 10^7*Chords.slope S x y*s*B ≤ S.d j*length S i x y) :
    S.d j*(S.r i*angle S i k x) ≤ 10^6*s*B := by
  have r := S.positive_r _ f.anchor.mem
  have q := S.positive_r _ f.sight.mem
  have d₀ := S.positive_d _ f.sight.mem
  obtain ⟨u,v⟩ := broad f tiny far turn
  have j₀ : 0 ≤ size S j x y := norm_nonneg _
  have b₀ : 0 < B := pos_of_mul_pos_right
    (by linarith only [v,mul_pos d₀ (length_pos f.anchor)] : 0 < size S j x y * B) j₀
  have w : 128*Chords.slope S x y*s ≤ size S j x y := by
    apply le_of_mul_le_mul_right _ b₀
    linarith only [small,v,mul_pos d₀ (length_pos f.anchor)]
  have p : 0 < size S j x y :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (slant k₀.hit narrow))
      h.positive) w
  have e := h.normal_error k₀ narrow f.narrow cap w
    (le_of_eq (div_mul_cancel₀ (length S j x y) p.ne').symm)
  rw [← mul_div_assoc,le_div_iff₀ p] at e
  have o : S.d j*(S.r i*angle S j k x) ≤ 10^6*s*B - s*B := by
    apply le_of_mul_le_mul_right _ (mul_pos p q)
    linarith only [mul_le_mul_of_nonneg_right u h.positive.le,
      mul_le_mul_of_nonneg_right e (mul_pos d₀ r).le,mul_pos (mul_pos h.positive b₀) (mul_pos p q)]
  have m : angle S i k x ≤ angle S i j x + angle S j k x :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith only [mul_le_mul_of_nonneg_left m (mul_pos d₀ r).le,o,
    mul_le_mul_of_nonneg_left turn d₀.le,mul_le_mul_of_nonneg_right room b₀.le]

end
end Voronoi.Passes
