import Voronoi.Barriers.Points

/-!
# The long chord cannot acquire an arbitrarily high angular speed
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

structure Sight (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x z : S.label) (f : Frame R3) (o : Bool)
    : Prop extends Stretch.Visit S a t i x z where
  localSign : ∃ W, On S z W ∧ 10*‖W-S.Q i z‖ ≤ length S i x z ∧
    sense f ((S.L x).residual W) = o

structure Rise (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i j : Finset S.label) (x z : S.label) (f : Frame R3) (o : Bool) : Prop where
  caps : Caps S f
  first : Sight S a t i x z f o
  last : Sight S a t j x z f o
  rise : 1000*S.r i ≤ S.r j
  close : 100*‖S.Q i x-S.Q j x‖ ≤ length S j x z

namespace Rise
variable (p : Rise S a t i j x z f o)
include p

theorem pr : 0 < S.r i := S.positive_r _ p.first.hit.mem

theorem gap : S.r i ≤ S.r j := by linarith only [p.rise,p.pr]

theorem far (h : On S z W) (s : ‖W-S.Q i z‖ ≤ length S i x z + length S j x z / 8) :
    16*S.r i*score S j x W ≤ length S i x z ^ 2 := by
  have d : ‖W-S.Q j x‖ ≤ 2*length S i x z+length S j x z/4 := by
    have e : ‖W-S.Q j x‖ ≤ ‖W-S.Q i z‖ + length S i x z + ‖S.Q i x-S.Q j x‖ := by
      unfold ShortPairs.length
      linarith only [norm_sub_le_norm_sub_add_norm_sub W (S.Q i x) (S.Q j x),
        norm_sub_le_norm_sub_add_norm_sub W (S.Q i z) (S.Q i x)]
    linarith only [e,s,p.close,length_pos p.last.hit]
  rcases le_total (score S j x W) 0 with l|l
  · have := p.pr
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) l).trans (sq_nonneg _)
  linarith only [remote p.last.hit h d,mul_le_mul_of_nonneg_right p.rise l,sq_nonneg (length S i x z)]

theorem orient : turns S i j x f o := by
  obtain ⟨W,a₀,b₀,d⟩ := p.first.localSign
  have h := losing p.first.hit a₀ b₀ (p.far a₀ (by
    linarith only [b₀,length_pos p.first.hit,length_pos p.last.hit]))
  rw [← d]
  exact h.orient p.caps p.first.hit.mem p.first.hit.left p.last.hit.mem p.last.hit.left

theorem rate : S.r i*length S j x z ≤ 100*S.r j*length S i x z := by
  by_contra! no
  obtain ⟨W,u,h,d⟩ := p.last.localSign
  have z₀ : ‖W-S.Q i x‖ ≤ 2*length S j x z := by
    have l := norm_sub_le_norm_sub_add_norm_sub W (S.Q j z) (S.Q j x)
    rw [← ShortPairs.length] at l
    linarith only [l,h,p.close,norm_sub_rev (S.Q j x) (S.Q i x),
      norm_sub_le_norm_sub_add_norm_sub W (S.Q j x) (S.Q i x),length_pos p.last.hit]
  have z₁ : S.r i*score S i x W ≤ 2*length S j x z*length S i x z := by
    linarith only [upper p.first.hit u,mul_le_mul_of_nonneg_right z₀
      (length_pos p.first.hit).le,sq_nonneg (length S i x z)]
  have l : 16*S.r j*score S i x W ≤ length S j x z^2 := by
    apply le_of_mul_le_mul_left _ p.pr
    linarith only [mul_le_mul_of_nonneg_left z₁ (S.positive_r _ p.last.hit.mem).le,
      mul_lt_mul_of_pos_right no (length_pos p.last.hit),
      mul_pos p.pr (sq_pos_of_pos (length_pos p.last.hit))]
  have neg := (losing p.last.hit u h l).orient p.caps p.last.hit.mem
    p.last.hit.left p.first.hit.mem p.first.hit.left
  rw [d] at neg
  exact p.orient.asymm neg

end Rise

end
end Voronoi.Barriers
