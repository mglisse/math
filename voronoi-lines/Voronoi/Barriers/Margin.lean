import Voronoi.Barriers.Extension

/-!
# How far the third line forces a normal to turn
-/

namespace Voronoi.Barriers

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
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}

theorem threshold (u : 0 ≤ s) (d : 0 < L) (r₀ : 0 < r)
    (g : 1000*r ≤ R) (h : 1000*r*s ≤ R*L) :
    4*r*(L+3*s)^2 ≤ R*(L*(L+s)) := by
  have b : 4*r*(L+3*s) ≤ R*L/3 := by
    linarith only [mul_le_mul_of_nonneg_right g d.le,h,mul_pos r₀ d]
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ L+3*s by positivity),
    mul_nonneg (show 0 ≤ R by linarith only [g,r₀]) (sq_nonneg L)]

namespace Aim
variable (p : Aim S i x z s W) (e : Stretch.Visit S a t i x z)
include p

theorem positive (u : 0 ≤ s) (d : S.Hit i x z) :
    0 < score S i x W := by
  have l := length_pos d
  exact pos_of_mul_pos_right ((mul_pos l (add_pos_of_pos_of_nonneg l u)).trans_le p.high)
    (by have := S.positive_r _ d.mem; positivity)

theorem loss (mi : k ∈ S.M) (mx : x ∈ k) (v : ‖S.Q k x-S.Q i x‖ ≤ s)
    (d : S.Hit i x z) (g : 1000*S.r i ≤ S.r k)
    (h : 1000*S.r i*s ≤ S.r k*length S i x z) :
    Loss S i k x W := by
  have r := S.positive_r _ d.mem
  have l := S.positive_r _ mi
  have z₀ := (norm_nonneg _).trans v
  refine ⟨p.positive z₀ d,?_⟩
  change 2*score S k x W ≤ score S i x W
  apply le_of_mul_le_mul_left _ (mul_pos r l)
  have f := (mul_le_mul_of_nonneg_left (p.avoid mi mx v) (show 0 ≤ 4*S.r i by positivity)).trans
    ((threshold z₀ (length_pos d) r g h).trans (mul_le_mul_of_nonneg_left p.high l.le))
  linarith only [f,mul_pos (mul_pos r l) (p.positive z₀ d)]

include e
theorem large (u : 0 ≤ s) (d : Loss S i k x W) :
    t i ≤ 128*S.r i*angle S i k x := by
  have r := S.positive_r _ e.hit.mem
  have l := length_pos e.hit
  have w := d.cost.trans (mul_le_mul_of_nonneg_left (p.width e) (by
    have : 0 ≤ angle S i k x := norm_nonneg _
    positivity))
  change score S i x W ≤ _ at w
  have v := p.high.trans (mul_le_mul_of_nonneg_left w (show 0 ≤ 2*S.r i by positivity))
  apply le_of_mul_le_mul_right _ (mul_pos e.pa (add_pos_of_pos_of_nonneg l u))
  have g : t i*a i ≤ 2*length S i x z := e.eq.symm.le.trans e.long
  linarith only [v,mul_le_mul_of_nonneg_right g (add_nonneg l.le u)]

omit e in
theorem far (h : Rise S a t i j x z f o) (u : 0 ≤ s) (c : 16*s ≤ length S j x z) :
    Loss S i j x W := by
  have l := length_pos h.first.hit
  have d := h.far p.on (by linarith only [p.span,c,l])
  refine ⟨p.positive u h.first.hit,?_⟩
  change 2*score S j x W ≤ score S i x W
  apply le_of_mul_le_mul_left _ h.pr
  linarith only [d,p.high,mul_nonneg l.le u,sq_nonneg (length S i x z)]

end Aim

end
end Voronoi.Barriers
