import Voronoi.ShortPairs.Lengths

/-!
# A short chord with one end close to a fixed point
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t h w g : Finset S.label → ℝ}
open Breadth Paths

structure Setup (S : Sample R3 χ) (a t : Finset S.label → ℝ) (K : ℝ)
    : Prop extends Measurements S a t where
  big : 1 ≤ K
  tilt : Near S a
  normals : Breadth.Common S 1

/-- The factor E may vary at each observation. Late slope bounds
only use E times the chord length, whereas the allowable width ratio
is quadratic in E. -/
structure Pin (S : Sample R3 χ) (a : Finset S.label → ℝ) (K : ℝ)
    (O : R3) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  near : 100*‖S.Q i x-O‖ ≤ length S i x y
  short : 1000000000*K*length S i x y ≤ S.d i
  thin : 100*a i ≤ 1
  slow : 100000000*‖(S.L x).u-(S.L y).u‖*length S i x y ≤ ‖side S i x y‖
  wide : ∃ E : ℝ, 1 ≤ E ∧ 1000000*E*length S i x y ≤ S.d i ∧
    a i*S.d i ≤ E^2*‖side S i x y‖

theorem Setup.pos (p : Setup S a t K) : 0 < K := lt_of_lt_of_le one_pos p.big

theorem Setup.band_top (p : Setup S a t K) (m : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) :
    ‖side S i x y‖ ≤ a i*S.d i := (p.band i m).2 _ mx _ my

namespace Pin
variable (f : Pin S a K O i x y)
include f

theorem pos : 0 < length S i x y := length_pos f.hit
theorem pr : 0 < S.r i := S.positive_r _ f.hit.mem
theorem pd : 0 < S.d i := S.positive_d _ f.hit.mem
theorem rate_pos : 0 < rate S i x y := ShortPairs.rate_pos f.hit

theorem spread (p : Setup S a t K) : 0 < ‖side S i x y‖ := by
  obtain ⟨E,_,_,w⟩ := f.wide
  exact pos_of_mul_pos_right ((mul_pos (p.pa _ f.hit.mem) f.pd).trans_le w) (sq_nonneg _)

omit f in
/-- The original comparison with the full band width implies the
weaker condition, taking the same factor at every observation. -/
theorem of_wide (p : Setup S a t K) (e : S.Hit i x y) (near : 100*‖S.Q i x-O‖ ≤ length S i x y)
    (short : 1000000000*K*length S i x y ≤ S.d i) (wide : a i*S.d i ≤ K*‖side S i x y‖) :
    Pin S a K O i x y := by
  have pos := length_pos e
  have pd := S.positive_d _ e.mem
  refine ⟨e,near,short,?_,?_,K,p.big,?_,?_⟩
  · have top := wide.trans (mul_le_mul_of_nonneg_left (side_le _ _ _ _) p.pos.le)
    apply le_of_mul_le_mul_right _ pd
    linarith only [top,short,pd]
  · have b := p.tilt i e.mem x e.left y e.right
    apply le_of_mul_le_mul_left _ p.pos
    have d := mul_le_mul_of_nonneg_right b (mul_pos p.pos pos).le
    linarith only [d,wide,mul_le_mul_of_nonneg_left short (p.pa i e.mem).le,
      mul_pos (p.pa i e.mem) pd]
  · linarith only [short,mul_pos p.pos pos]
  · have v := mul_le_mul_of_nonneg_left p.big p.pos.le
    linarith only [wide,mul_le_mul_of_nonneg_right v (norm_nonneg (side S i x y))]

theorem drift (g : Pin S a K O j x y) (le : length S i x y ≤ length S j x y) :
    50*‖S.Q i x-S.Q j x‖ ≤ length S j x y := by
  linarith only [f.near,g.near,le,norm_sub_le_norm_sub_add_norm_sub (S.Q i x) O (S.Q j x),
    norm_sub_rev O (S.Q j x)]

theorem cross (g : Pin S a K O j x y) (big : 100*length S i x y ≤ length S j x y) :
    20*‖S.Q i y-S.Q j x‖ ≤ length S j x y := by
  have b := f.drift g (by linarith only [big,f.pos])
  have u : ‖S.Q i y-S.Q j x‖ ≤ length S i x y + ‖S.Q i x-S.Q j x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith only [b,u,big,g.pos]

end Pin

end
end Voronoi.ShortPairs
