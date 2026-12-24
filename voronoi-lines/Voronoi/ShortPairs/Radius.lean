import Voronoi.ShortPairs.Gap

/-!
# Radius comparison at a node visited by a recurring short or long pair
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

/-- The two short partners need not be the same line. A second shared
line is needed only if the first short partner does not win again. -/
theorem radius (p : Measurements S a t) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (mx : x ∈ i) (lx : x ∈ j) (mu : u ∈ i) (lv : v ∈ j)
    (cap : ‖normal S i x-normal S j x‖ ≤ 1) (near : ‖ray S i x u-ray S j x v‖ ≤ 1/64)
    (b : 1 ≤ K) (l : a i*S.d i ≤ K*‖side S i x u‖)
    (r : a j*S.d j ≤ K*‖side S j x v‖)
    (small : ‖S.Q i u-S.Q i x‖ ≤ s) (later : ‖S.Q j v-S.Q j x‖ ≤ s)
    (shift : ‖S.Q i x-S.Q j x‖ ≤ s)
    (d₀ : 200*K*s ≤ S.d i) (d₁ : 200*K*s ≤ S.d j)
    (shared : u ∈ j ∨ ∃ y ∈ i, y ∈ j ∧ 100*K*s ≤ ‖S.Q i y-S.Q i x‖ ∧
      0 < ‖S.Q i y-S.Q i x‖) : S.r j < 64*S.r i := by
  by_contra! far
  have ps := (norm_nonneg _).trans small
  have pk : 0 < K := by linarith
  have di := S.positive_d _ mi
  have dj := S.positive_d _ mj
  have pr := S.positive_r _ mi
  have le : S.r i ≤ S.r j := by linarith only [far,pr]
  have z : 0 < ‖side S i x u‖ := pos_of_mul_pos_right
    ((mul_pos (p.pa _ mi) di).trans_le l) pk.le
  have z' : 0 < ‖side S j x v‖ := pos_of_mul_pos_right
    ((mul_pos (p.pa _ mj) dj).trans_le r) pk.le
  have up := upper mi mj mx lx mu lv cap near (lt_min z z') (min_le_left _ _)
    (min_le_right _ _) small later shift le
  have r₀ : s ≤ 100*K*s := by linarith only [ps,mul_le_mul_of_nonneg_right b ps]
  have r₁ : 100*K*s ≤ S.d j := by linarith only [d₁,mul_pos pk dj, mul_nonneg pk.le ps]
  have hit : ∃ y ∈ i, 0 < ‖S.Q i y-S.Q i x‖ ∧ 100*K*s ≤ ‖S.Q i y-S.Q i x‖ ∧
      (u ∈ j ∨ y ∈ j) := by
    rcases shared with h|⟨y,e,f,g,u⟩
    · obtain ⟨y,e,d⟩ := Travel.distant mi x
      exact ⟨y,e,by linarith only [d,di],by linarith only [d,d₀],.inl h⟩
    exact ⟨y,e,u,g,.inr f⟩
  obtain ⟨y,my,o,q,e⟩ := hit
  have lo := lower mi mj mx lx my (shift.trans (r₀.trans q)) far
  have u₁ : ‖side S i x y‖ ≤ K*‖side S i x u‖ := ((p.band _ mi).2 _ mx _ my).trans l
  let d := min ‖S.Q i y-S.Q i x‖ (S.d j)
  have pd : 0 < d := lt_min o dj
  have c : d ≤ ‖S.Q i y-S.Q i x‖ := min_le_left _ _
  refine incompatible o (lt_min z z') ps (norm_nonneg _) pk pd (le_min q r₁) c lo up
    (scaled o.le b c (norm_nonneg _) u₁ ?_)
  rcases e with g|g
  · exact scale_short c (r₀.trans r₁) b (p.pa _ mj).le (norm_nonneg _) o.le r u₁
      (other_width p mj lx g shift) small
  exact scale_long c (min_le_right _ _) (r₀.trans q) pd.le o.le (p.pa _ mj).le b r
    (other_width p mj lx g shift) z'.le

end
end Voronoi.ShortPairs
