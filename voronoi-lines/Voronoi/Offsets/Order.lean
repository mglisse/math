import Voronoi.Offsets.Travel
import Voronoi.Offsets.Rates

/-!
# Well separated distances to the partner reverse the order of the lengths
-/

namespace Voronoi.Offsets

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

theorem order_algebra (q : 0 < R) (b : 0 < B) (v : 0 < A) (w : 0 < C)
    (low : 500000*B ≤ M) (high : M*A ≤ 100*B*C)
    (alt : r ≤ 1000*R ∨ 1000000*r*B ≤ 64*M*R) :
    r*A < R*C := by
  apply lt_of_mul_lt_mul_left _ b.le
  have g : 500000*r*B ≤ 1000*M*R := by
    have e := mul_le_mul_of_nonneg_right low q.le
    rcases alt with a|a
    · linarith only [e,mul_le_mul_of_nonneg_right a b.le]
    · linarith only [a,e,mul_pos q b]
  linarith only [mul_le_mul_of_nonneg_right high q.le,mul_le_mul_of_nonneg_right g v.le,
    mul_pos (mul_pos q b) w]

/-- At the contact whose distance to the partner is larger, the
short chord itself must be shorter. There is no ordering hypothesis on
the two sphere radii. -/
theorem reversed (m : Measurements S a t) (f : S.Hit i x y) (g : S.Hit j x y)
    (axial : 10*size S i x y ≤ length S i x y)
    (thin : 10000*Chords.slope S x y * length S i x y ≤ size S i x y)
    (later : length S j x y ≤ B)
    (base : size S j x y = Chords.slope S x y * B)
    (far : 1000000*size S j x y ≤ size S i x y)
    (near : 1000000*B ≤ S.d j)
    (shape : 100*a j ≤ 1) (same : ∀ z ∈ j, ‖(S.L z).u-(S.L x).u‖ ≤ 1/2)
    (cap : angle S i j x ≤ 1)
    (pressure : 10000000*length S j x y ≤ Chords.slope S x y*t j) :
    length S i x y < length S j x y := by
  have small : Chords.slope S x y ≤ 1/2 := same y g.right
  obtain ⟨low,high⟩ := slow f g axial small cap thin later base far
  have b := (length_pos g).trans_le later
  have p := rate_pos f
  have q := rate_pos g
  have h := S.positive_r _ g.mem
  rw [← rate_mul f,← rate_mul g]
  apply order_algebra h b p q low high
  rcases le_total (S.r i) (1000*S.r j) with s|s
  · exact Or.inl s
  right
  have cost : 100000*S.r j*angle S j i x ≤ t j := by
    apply le_of_mul_le_mul_left _ (slant f axial)
    have less : rate S i x y ≤ rate S j x y := by
      apply le_of_mul_le_mul_left _ b
      linarith only [high,mul_le_mul_of_nonneg_right low p.le,mul_pos b q]
    have err := mul_le_mul_of_nonneg_left (two f g small cap) h.le
    rw [angle,norm_sub_rev (normal S j x)]
    change Chords.slope S x y * (100000 * S.r j * angle S i j x) ≤ _
    rw [← rate_mul g] at pressure
    linarith only [pressure,err,mul_le_mul_of_nonneg_left less h.le,mul_pos h q]
  have z := fly m g.mem g.left f.mem f.left shape same s cost
  rw [norm_sub_rev] at z
  linarith only [z,mul_le_mul_of_nonneg_left near (S.positive_r _ f.mem).le]

end
end Voronoi.Offsets
