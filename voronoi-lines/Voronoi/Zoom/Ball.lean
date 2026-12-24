import Voronoi.Zoom.Turn
import Voronoi.Widths.Radius

/-!
# One ball identifies a radius band and a normal
-/

namespace Voronoi.Zoom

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

/-- The spatial scale of a record can vary with each use. -/
structure Fits (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) (O : R3) (s : ℝ) : Prop where
  hit : S.Hit i x y
  one : ‖S.Q i x-O‖ ≤ s
  two : ‖S.Q i y-O‖ ≤ s

namespace Fits

variable (f : Fits S i x y O s) (g : Fits S j x y O s)
include f

theorem short : length S i x y ≤ 2*s := by
  have b := norm_sub_le_norm_sub_add_norm_sub (S.Q i x) O (S.Q i y)
  rw [norm_sub_rev O] at b
  unfold length
  first | linarith only [f.one,f.two,b] | (rw [norm_sub_rev]; linarith only [f.one,f.two,b])

theorem positive : 0 < s := by linarith only [length_pos f.hit,f.short]

include g

theorem travel : ‖S.Q j x-S.Q i x‖ ≤ 2*s := by
  have b := norm_sub_le_norm_sub_add_norm_sub (S.Q j x) O (S.Q i x)
  rw [norm_sub_rev O] at b
  linarith only [b,f.one,g.one]

theorem normal_error (axial : 10*size S j x y ≤ length S j x y)
    (cap : Chords.slope S x y ≤ 1/2) (small : angle S i j x ≤ 1)
    (stable : 128*Chords.slope S x y*s ≤ size S i x y)
    (width : length S i x y ≤ E*size S i x y) :
    S.r i*angle S i j x ≤ 192*s*E := by
  have q := slant g.hit axial
  have p : 0 < size S i x y := by
    linarith only [stable,mul_pos q f.positive]
  have cost : 32*Chords.slope S x y*(length S j x y + ‖S.Q j x-S.Q i x‖) ≤
      size S i x y := by
    linarith only [stable,mul_le_mul_of_nonneg_left g.short q.le,
      mul_le_mul_of_nonneg_left (f.travel g) q.le]
  have b := turn f.hit g.hit axial cap small p cost
  have h : length S i x y + length S j x y + ‖S.Q j x-S.Q i x‖ ≤ 6*s := by
    linarith only [f.short,g.short,f.travel g]
  apply le_of_mul_le_mul_left _ p
  linarith only [b,mul_le_mul_of_nonneg_left h (length_pos f.hit).le,
    mul_le_mul_of_nonneg_right width f.positive.le]

theorem radius (m₀ : Measurements S a t)
    (axial : 10*size S j x y ≤ length S j x y)
    (cap : Chords.slope S x y ≤ 1/2) (small : angle S i j x ≤ 1)
    (stable : 128*Chords.slope S x y*s ≤ size S i x y)
    (width : length S i x y ≤ E*size S i x y)
    (tiny : 4*s ≤ S.d i) (pay : 4000*s*E ≤ t i) :
    S.r j < 64*S.r i := by
  by_contra! h
  have l := Widths.pressure m₀ f.hit g.hit
    (by rw [norm_sub_rev]; linarith only [f.travel g,tiny]) h
  linarith only [l,pay,f.normal_error g axial cap small stable width,m₀.pt _ f.hit.mem]

end Fits

end
end Voronoi.Zoom
