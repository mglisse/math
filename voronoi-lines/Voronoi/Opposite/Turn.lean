import Voronoi.Opposite.Parallel

/-!
# A bound on the turn from the short chord at one mark alone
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

theorem axes (h : S.Hit i x u) (mj : j ∈ S.M) (mx : x ∈ j)
    (turn : Chords.slope S x u ≤ 1) (cap : angle S i j x ≤ 1) :
    Chords.slope S x u*angle S i j x ≤ 16*(slope S i x u+slope S j x u) := by
  rcases (Chords.slope_nonneg S x u).eq_or_lt with q|q
  · rw [← q,zero_mul]
    unfold ShortPairs.slope
    positivity
  have v := Bundle.axes (S.L u).unit (S.L x).unit one_pos
    q (one_mul _).le turn
    (norm_normal h.mem h.left) (norm_normal mj mx) cap
  rwa [normal_orth,normal_orth,abs_zero,add_zero,add_zero,div_one] at v

theorem slope_rate (h : S.Hit i x u) : slope S i x u ≤ rate S i x u := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ h.mem)
  rw [rate_mul h]
  exact (slope_size h.mem x u).1

/-- Only the first mark needs to see u. We are free to choose T as
long as it covers the displacement and the transverse width divided
by the gap between the lines. -/
theorem turn (h : S.Hit i x u) (mj : j ∈ S.M) (mx : x ∈ j)
    (narrow : Chords.slope S x u ≤ 1) (cap : angle S i j x ≤ 1)
    (pos : 0 < T) (reach : ‖S.Q i u-S.Q j x‖ ≤ T)
    (wide : 64*‖side S i x u‖ ≤ Chords.slope S x u*T) :
    S.r i*S.r j*Chords.slope S x u*angle S i j x ≤
      64*(S.r j*ShortPairs.length S i x u+S.r i*T) := by
  have r := S.positive_r _ h.mem
  have s := S.positive_r _ mj
  have e : 0 ≤ angle S i j x := norm_nonneg _
  have g : S.r j*Chords.slope S x u*angle S i j x ≤
      64*(S.r j*slope S i x u+T) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [opposite h mj mx reach,
      mul_le_mul_of_nonneg_right (axes h mj mx narrow cap) (mul_pos pos s).le,
      mul_le_mul_of_nonneg_left wide (mul_nonneg s.le e),
      mul_nonneg (mul_pos s pos).le (show 0 ≤ slope S i x u from abs_nonneg _),sq_pos_of_pos pos]
  linarith only [mul_le_mul_of_nonneg_left g r.le,
    mul_le_mul_of_nonneg_left (slope_size h.mem x u).1 s.le]

end
end Voronoi.Opposite
