import Voronoi.ShortPairs.Facing

/-!
# An upper bound from two short chords incident to the same line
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

theorem ray_own (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) (p : 0 < ‖side S i x y‖) :
    0 ≤ inner ℝ (normal S i x) (ray S i x y) := by
  apply nonneg_of_mul_nonneg_right _ p
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 2) (S.positive_r _ mi))
  rw [ray_dot S i i x y p,Breadth.chord mi mx my]
  exact sq_nonneg _

theorem ray_bound (mi : i ∈ S.M) (mx : x ∈ i) (p : 0 < H) (l : H ≤ ‖side S j x y‖)
    (u : ‖S.Q j y-S.Q i x‖ ≤ 2*s) (pr : 0 < r) (rr : r ≤ S.r i) :
    inner ℝ (normal S i x) (ray S j x y) ≤ 2*s^2/(r*H) := by
  rw [le_div_iff₀ (mul_pos pr p)]
  rcases le_total (inner ℝ (normal S i x) (ray S j x y)) 0 with b|b
  · exact (mul_nonpos_of_nonpos_of_nonneg b (mul_pos pr p).le).trans (by positivity)
  have f := (Breadth.support mi mx j y).trans (pow_le_pow_left₀ (norm_nonneg _) u 2)
  rw [← ray_dot S j i x y (p.trans_le l)] at f
  have h := mul_le_mul_of_nonneg_left (mul_le_mul rr l p.le (S.positive_r _ mi).le) b
  linarith only [f,h]

/-- At the two marks, u and v can be different short partners of x.
All three distances on the right of the hypotheses use one scale s. -/
theorem upper (mi : i ∈ S.M) (mj : j ∈ S.M) (mx : x ∈ i) (lx : x ∈ j)
    (mu : u ∈ i) (lv : v ∈ j) (cap : ‖normal S i x-normal S j x‖ ≤ 1)
    (near : ‖ray S i x u-ray S j x v‖ ≤ 1/64)
    (p : 0 < H) (l : H ≤ ‖side S i x u‖) (b : H ≤ ‖side S j x v‖)
    (small : ‖S.Q i u-S.Q i x‖ ≤ s) (later : ‖S.Q j v-S.Q j x‖ ≤ s)
    (shift : ‖S.Q i x-S.Q j x‖ ≤ s) (rr : S.r i ≤ S.r j) :
    S.r i*H*‖normal S i x-normal S j x‖ ≤ 64*s^2 := by
  have f : ‖S.Q i u-S.Q i x‖ ≤ 2*s := by linarith only [small,norm_nonneg (S.Q i u-S.Q i x)]
  have g : ‖S.Q j v-S.Q i x‖ ≤ 2*s := by
    linarith only [later,shift,norm_sub_rev (S.Q i x) (S.Q j x),
      norm_sub_le_norm_sub_add_norm_sub (S.Q j v) (S.Q j x) (S.Q i x)]
  have e : ‖S.Q i u-S.Q j x‖ ≤ 2*s := by
    linarith only [small,shift,norm_sub_le_norm_sub_add_norm_sub (S.Q i u) (S.Q i x) (S.Q j x)]
  have r := S.positive_r _ mi
  have y := facing (norm_normal mi mx) (norm_normal mj lx) cap (S.L x).unit
    (normal_orth _ _ _) (normal_orth _ _ _) (ray_unit S i x u (p.trans_le l))
    (ray_orth S i x u) near (ray_own mi mx mu (p.trans_le l)) (ray_own mj lx lv (p.trans_le b))
    (ray_bound mi mx p l f r le_rfl) (ray_bound mi mx p b g r le_rfl) (ray_bound mj lx p l e r rr)
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos r p)] at y
  linarith only [y]

end
end Voronoi.ShortPairs
