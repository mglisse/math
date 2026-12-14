import Voronoi.Exponent.ChartTest

/-!
# Reserving a first annulus and shifting the center to one of its marks

A final annulus provides a uniform cap for the intervening annuli.
-/

namespace Voronoi.Exponent

open Set Finset Count Nearest Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ κ K t : ℝ} {n b : ℕ}

namespace Count.Annuli

def select (A : Annuli b κ) (u : Fin n ↪o Fin b) : Annuli n κ where
  core := A.core
  lo i := A.lo (u i)
  hi i := A.hi (u i)
  core_pos := A.core_pos
  lo_pos _ := A.lo_pos _
  valid _ := A.valid _
  near _ := A.near _
  gaps _ _ h := A.gaps (u.strictMono h)

theorem hi_pos (A : Annuli n κ) (j) : 0 < A.hi j := (A.lo_pos _).trans_le (A.valid j)

def mid (k : Fin n) : Fin (n+2) := k.succ.castSucc

theorem after (k : Fin n) : 0 < mid k := Fin.succ_pos k
theorem before_last (k : Fin n) : mid k < Fin.last (n+1) := Fin.castSucc_lt_last _

def middle (A : Annuli (n+2) κ) (p : 0 < κ) : Annuli n (κ/2) where
  core := 2*A.hi 0
  lo i := A.lo (mid i)
  hi i := A.hi (mid i)
  core_pos := mul_pos (by norm_num) (A.hi_pos _)
  lo_pos _ := A.lo_pos _
  valid _ := A.valid _
  near i := by linarith only [A.gaps (after i)]
  gaps i j h := by
    have d : mid i < mid j := Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h)
    linarith only [A.gaps d,mul_pos p (A.hi_pos (mid i))]

end Count.Annuli

namespace Local

open Count.Annuli

structure Spacing (K μ κ : ℝ) : Prop where
  pos : 0 < μ
  small : μ ≤ 1
  gap : 16 ≤ μ^2*κ
  cap : 4*K ≤ μ*κ

theorem spacing (K : ℝ) (p : 0 < μ) (small : μ ≤ 1) : ∃ κ, Spacing K μ κ := by
  let κ := max (16/μ^2) (4*K/μ)
  refine ⟨κ,p,small,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos p)).mp (le_max_left _ _)
  · rw [mul_comm μ]
    exact (div_le_iff₀ p).mp (le_max_right _ _)

namespace Spacing

variable (d : Spacing K μ κ) {A : Annuli (n+2) κ} {a : Fin (n+2)}
include d

theorem positive : 0 < κ := pos_of_mul_pos_right
  (lt_of_lt_of_le (by norm_num) d.gap) (sq_nonneg _)

theorem strong : 2 ≤ μ*κ := by
  have h := mul_le_mul_of_nonneg_right (pow_le_of_le_one d.pos.le d.small (by
    decide : (2:ℕ) ≠ 0)) d.positive.le
  linarith only [h,d.gap]

theorem short (last : A.lo (Fin.last (n+1)) ≤ 2*K) (lt : a < Fin.last (n+1)) :
    2*A.hi a ≤ μ := by
  apply (mul_le_mul_iff_right₀ (show 0 < 2*K from (A.lo_pos _).trans_le last)).mp
  linarith only [mul_le_mul_of_nonneg_right d.cap (A.hi_pos a).le,
    mul_le_mul_of_nonneg_left ((A.gaps lt).trans last) d.pos.le]

theorem fine (last : A.lo (Fin.last (n+1)) ≤ 2*K) : Fine (A.middle d.positive) μ :=
  ⟨by linarith only [d.gap],fun k => d.short last (before_last k)⟩

theorem shift (A : Annuli (n+2) κ) (k : Fin n) (low : A.lo (mid k) ≤ t) :
    A.hi 0 ≤ μ/2*t := by
  linarith only [mul_le_mul_of_nonneg_right d.strong (A.hi_pos (0 : Fin (n+2))).le,
    mul_le_mul_of_nonneg_left ((A.gaps (after k)).trans low) d.pos.le]

end Spacing

theorem shifted_along {O T P X : E} (p : 0 < ‖X-P‖)
    (shift : ‖O-P‖ ≤ μ/2*‖X-P‖) (dir : ‖Frame.direction (X-P)-T‖ ≤ μ/2) :
    Along O T X ‖X-P‖ μ := by
  have eq : X-O-‖X-P‖ • T = ‖X-P‖ • (Frame.direction (X-P)-T)-(O-P) := by
    rw [smul_sub,← Frame.dir_eq p]; abel
  unfold Along
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]
  linarith only [shift,mul_le_mul_of_nonneg_left dir p.le]

end Local
end Voronoi.Exponent
