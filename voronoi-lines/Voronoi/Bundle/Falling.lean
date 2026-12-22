import Voronoi.Bundle.Last
import Voronoi.Bundle.Steps

/-!
# Decreasing angles as the diameter increases
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Fall (c δ K R : ℝ) : Prop where
  pd : 0 < δ
  pk : 0 < K
  one : 1 ≤ R
  step : 10000*thinRatio c^3 ≤ c*R
  jump : 8*K*cone (16/c)*thinRatio c^2 ≤ c*R

theorem fall (p : 0 < c) (d : 0 < δ) (k : 0 < K) : ∃ R, Fall c δ K R := by
  let B := 10000*thinRatio c^3
  let A := 8*K*cone (16/c)*thinRatio c^2
  refine ⟨max 1 (max (B/c) (A/c)),d,k,le_max_left _ _,?_,?_⟩
  · rw [mul_comm c,← div_le_iff₀ p]
    exact le_max_of_le_right (le_max_left _ _)
  rw [mul_comm c,← div_le_iff₀ p]
  exact le_max_of_le_right (le_max_right _ _)

namespace Thin
variable (p : Thin S c θ E i x y) (t : Thin S c θ E j u v)
include p

theorem high : 1 ≤ thinRatio c^3 := one_le_pow₀ (thinRatio_ge p.pc p.cap)

theorem gap (s₀ : Fall c δ K R) (o : R*S.d i ≤ S.d j) :
    10000*thinRatio c^3*S.d i ≤ c*S.d j :=
  (mul_le_mul_of_nonneg_right s₀.step p.pd.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left o p.pc.le])

include t
theorem turn (a : Restricted S c θ E i) (b : Restricted S c θ E j)
    (cap : ‖view S i-view S j‖ ≤ 1) (s₀ : Fall c δ K R)
    (o : R*S.d i ≤ S.d j) (size : mass S j ≤ thinRatio c^3*mass S i) :
    c*aperture S i ≤ θ*‖view S i-view S j‖ ∧
    θ*‖view S i-view S j‖ ≤ 2*cone (16/c)*aperture S i := by
  obtain ⟨r,l,v₀⟩ := p.late t a b cap p.high size (p.gap s₀ o)
  have w : ‖(S.L y).u-(S.L x).u‖ ≤ θ := (norm_sub_rev _ _).le.trans p.slope
  have g : aperture S j ≤ aperture S i := by
    linarith only [r,mul_le_mul_of_nonneg_right p.cap p.ap.le,p.ap]
  constructor
  · have u₀ := travel_angle S i j y x
    linarith only [u₀,l,v₀,p.small,p.large,mul_pos p.pc p.ap,
      mul_le_mul_of_nonneg_right w (norm_nonneg (view S i-view S j))]
  linarith only [p.distance t cap,mul_le_mul_of_nonneg_left g p.qp.le]

theorem growth (s₀ : Fall c δ K R)
    (lo : c*aperture S i ≤ θ*‖view S i-N‖)
    (hi : θ*‖view S j-N‖ ≤ 2*cone (16/c)*aperture S j)
    (l : mass S j ≤ thinRatio c^2 * mass S i) (o : R*S.d i ≤ S.d j) :
    4*K*‖view S j-N‖ ≤ ‖view S i-N‖ := by
  apply le_of_mul_le_mul_left _ (mul_pos p.pt t.pd)
  unfold mass at l
  linarith only [mul_le_mul_of_nonneg_right lo t.pd.le,
    mul_le_mul_of_nonneg_left hi (mul_pos s₀.pk t.pd).le,
    mul_le_mul_of_nonneg_left l (mul_pos s₀.pk p.qp).le,
    mul_le_mul_of_nonneg_right s₀.jump (mul_pos p.pd p.ap).le,
    mul_le_mul_of_nonneg_right o (mul_pos p.pc p.ap).le]

end Thin

theorem Thin.seen (p : Thin S c θ E i x y) (d : 0 < δ)
    (near : ‖view S i-N‖ ≤ δ/2) (fit : 402*θ ≤ δ*c)
    (lo : c*aperture S i ≤ θ*‖view S i-N‖) : Seen S δ N i x y := by
  refine ⟨p.toPose,p.hit,near,?_⟩
  apply le_of_mul_le_mul_left _ p.pt
  linarith only [mul_le_mul_of_nonneg_left lo d.le,mul_le_mul_of_nonneg_right fit p.ap.le]

end
end Voronoi.Bundle
