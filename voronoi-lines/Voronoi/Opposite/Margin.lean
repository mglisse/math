import Voronoi.Opposite.Turn

/-!
# A local test length and the comparison of radii
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

/-- Allow the distance T of the two test points to be chosen locally.
The cost to the angular estimate is proportional to T times the
aspect ratio divided by the direction gap. -/
structure Test (S : Sample R3 χ) (a : Finset S.label → ℝ) (M T : ℝ)
    (i : Finset S.label) (x u : S.label) : Prop where
  hit : S.Hit i x u
  pa : 0 < a i
  big : 1 ≤ M
  narrow : Chords.slope S x u ≤ 1
  short : ShortPairs.length S i x u ≤ T
  wide : 64*‖side S i x u‖ ≤ Chords.slope S x u*T
  room : 1000000*M*a i*T ≤ Chords.slope S x u*S.d i

namespace Test
variable (b : Test S a M T i x u)
include b

theorem pd : 0 < S.d i := S.positive_d _ b.hit.mem
theorem pr : 0 < S.r i := S.positive_r _ b.hit.mem
theorem pt : 0 < T := (length_pos b.hit).trans_le b.short
theorem pm : 0 < M := one_pos.trans_le b.big
theorem ps : 0 < Chords.slope S x u := by
  apply pos_of_mul_pos_left _ b.pd.le
  exact (mul_pos (mul_pos (mul_pos (by norm_num) b.pm) b.pa) b.pt).trans_le b.room

theorem strong (mj : j ∈ S.M) (mx : x ∈ j) (cap : angle S i j x ≤ 1)
    (reach : ‖S.Q i u-S.Q j x‖ ≤ T) :
    10000*M*(a i*S.d i)*(S.r i*S.r j)*angle S i j x ≤
      (S.r i+S.r j)*S.d i^2 := by
  have r := S.positive_r _ mj
  have t := turn b.hit mj mx b.narrow cap b.pt reach b.wide
  have f : S.r i*S.r j*Chords.slope S x u*angle S i j x ≤
      64*((S.r i+S.r j)*T) := by
    linarith only [t,mul_le_mul_of_nonneg_left b.short r.le]
  apply le_of_mul_le_mul_left _ b.ps
  linarith only [mul_le_mul_of_nonneg_right f (mul_pos (mul_pos b.pm b.pa) b.pd).le,
    mul_le_mul_of_nonneg_right b.room (mul_pos (add_pos b.pr r) b.pd).le,
    mul_pos (mul_pos b.ps (add_pos b.pr r)) (sq_pos_of_pos b.pd)]

theorem radius (p : Measurements S a t) (mj : j ∈ S.M) (mx : x ∈ j)
    (cap : angle S i j x ≤ 1) (reach : ‖S.Q i u-S.Q j x‖ ≤ T)
    (shift : 2*‖S.Q i x-S.Q j x‖ ≤ S.d i) : S.r j < 64*S.r i := by
  by_contra! h
  obtain ⟨z,m,d⟩ := Travel.distant b.hit.mem x
  have l := ShortPairs.lower b.hit.mem mj b.hit.left mx m (by linarith only [shift,d]) h
  have w : ‖side S i x z‖ ≤ a i*S.d i := (p.band _ b.hit.mem).2 _ b.hit.left _ m
  have e : 0 ≤ angle S i j x := norm_nonneg _
  rw [← ShortPairs.angle] at l
  have g : S.d i^2 ≤ 16*S.r i*(a i*S.d i)*angle S i j x := by
    linarith only [l,pow_le_pow_left₀ b.pd.le d 2,
      mul_le_mul_of_nonneg_left w (mul_nonneg b.pr.le e)]
  linarith only [b.strong mj mx cap reach,
    mul_le_mul_of_nonneg_right b.big (mul_nonneg (mul_pos (mul_pos b.pa b.pd)
      (mul_pos b.pr (S.positive_r _ mj))).le e),
    mul_le_mul_of_nonneg_right h (sq_nonneg (S.d i)),
    mul_le_mul_of_nonneg_left g (S.positive_r _ mj).le,
    mul_pos b.pr (sq_pos_of_pos b.pd)]

end Test

end
end Voronoi.Opposite
