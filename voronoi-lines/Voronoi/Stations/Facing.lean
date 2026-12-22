import Voronoi.Stations.Frame

/-!
# One-sided test for a chord between two lines
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- Suppose the reference normal points from the observed line toward its
competitor at this station. Then an almost transverse chord to the competitor
has the opposite third coordinate to the change of normal. -/
theorem facing (c : ‖N-b.T‖ ≤ 1/100000000) (t : ‖X-b.T‖ ≤ 1/100000000)
    (a : Along b (X-N)) (nz : 0 < ‖X-N‖) (d : 0 < ‖W‖)
    (small : 10*|inner ℝ W b.N| ≤ ‖W‖)
    (side : 0 ≤ inner ℝ N W)
    (test : 100*inner ℝ X W ≤ ‖X-N‖*‖W‖) :
    inner ℝ (X-N) b.e * inner ℝ W b.e < 0 := by
  have g : 10*|inner ℝ W b.T| ≤ ‖W‖ := by
    have low := (abs_real_inner_le_norm (N-b.T) W).trans
      (mul_le_mul_of_nonneg_right c d.le)
    have high := (abs_real_inner_le_norm (X-b.T) W).trans
      (mul_le_mul_of_nonneg_right t d.le)
    have tiny : ‖X-N‖ ≤ 1/1000 := by
      linarith only [norm_sub_le_norm_sub_add_norm_sub X b.T N,norm_sub_rev b.T N,c,t]
    rw [inner_sub_left] at low high
    rw [real_inner_comm b.T,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
    exact abs_le.mpr ⟨by linarith only [d,(abs_le.mp low).2,side],
      by linarith only [d,(abs_le.mp high).1,mul_le_mul_of_nonneg_right tiny d.le,test]⟩
  have e : 8*‖W‖ ≤ 10*|inner ℝ W b.e| := by
    linarith only [b.norm_bound W,g,small]
  by_contra! h
  have p := mul_le_mul a.signed e (by positivity) (by positivity)
  have w := (abs_le.mp (show
      |inner ℝ (X-N) W-inner ℝ (X-N) b.e * inner ℝ W b.e| ≤ ‖X-N‖*‖W‖/100 by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_comm]
    exact a.product W)).1
  rw [inner_sub_left] at w
  rw [mul_mul_mul_comm (100:ℝ),← abs_mul,abs_of_nonneg h] at p
  linarith only [mul_pos nz d,p,w,side,test]

/-- Difference of two points at the same signed station. -/
def chord (B₁ B₂ : Site R3) (T : ℝ) := B₂.atStation T-B₁.atStation T

theorem chord_affine (B₁ B₂ : Site R3) (T : ℝ) :
    chord B₁ B₂ T = B₂.p-B₁.p + T • (B₂.u-B₁.u) := by
  rw [chord,Site.atStation,Site.atStation,smul_sub]
  abel

theorem chord_rev (B₁ B₂ : Site R3) (T : ℝ) :
    chord B₂ B₁ T = -chord B₁ B₂ T := (neg_sub ..).symm

theorem chord_le (p : ‖B₁.p‖ ≤ s) (q : ‖B₂.p‖ ≤ s)
    (t : 100*s ≤ |T|) (h : ‖B₂.u-B₁.u‖ ≤ 1/100) :
    ‖chord B₁ B₂ T‖ ≤ |T| := by
  rw [chord_affine]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [norm_sub_le B₂.p B₁.p,q,p,t,mul_le_mul_of_nonneg_left h (abs_nonneg T),
    abs_nonneg T]

/-- Only one transition range can violate this condition. -/
def Dominant (B₁ B₂ : Site R3) (T : ℝ) :=
  2*‖B₂.p-B₁.p‖ ≤ |T| * ‖B₂.u-B₁.u‖ ∨ 2*(|T| * ‖B₂.u-B₁.u‖) ≤ ‖B₂.p-B₁.p‖

theorem Dominant.symm (p : Dominant B₁ B₂ T) : Dominant B₂ B₁ T := by
  unfold Dominant
  rw [norm_sub_rev B₁.p,norm_sub_rev B₁.u]
  exact p

theorem Dominant.large (p : Dominant B₁ B₂ T) :
    |T| * ‖B₂.u-B₁.u‖ ≤ 2*‖chord B₁ B₂ T‖ := by
  rw [chord_affine]
  have z := norm_sub_le (B₂.p-B₁.p + T • (B₂.u-B₁.u)) (B₂.p-B₁.p)
  have y := norm_sub_le (B₂.p-B₁.p + T • (B₂.u-B₁.u)) (T • (B₂.u-B₁.u))
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at z
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at y
  rcases p with h|h
  · linarith only [z,h]
  linarith only [y,h,mul_nonneg (abs_nonneg T) (norm_nonneg (B₂.u-B₁.u))]

theorem Dominant.chord_small (p : Dominant B₁ B₂ T)
    (u : ‖B₁.u-b.N‖ ≤ 1/100000000) (q : ‖B₂.p‖ ≤ s)
    (t : 100*s ≤ |T|) (h : ‖B₂.u-B₁.u‖ ≤ 1/100) :
    10*|inner ℝ (chord B₁ B₂ T) b.N| ≤ ‖chord B₁ B₂ T‖ := by
  have a : |inner ℝ (B₂.p-B₁.p) B₁.u| ≤ s*‖B₂.u-B₁.u‖ := by
    have r := (abs_real_inner_le_norm B₂.p (B₂.u-B₁.u)).trans
      (mul_le_mul_of_nonneg_right q (norm_nonneg _))
    simpa only [inner_sub_left,inner_sub_right,B₁.orth,B₂.orth,zero_sub,sub_zero,abs_neg] using r
  have d : 100*|inner ℝ (B₂.u-B₁.u) B₁.u| ≤ ‖B₂.u-B₁.u‖ := by
    have e := norm_sub_sq_real B₂.u B₁.u
    rw [B₂.unit,B₁.unit] at e
    rw [inner_sub_left,B₁.direction_sq,abs_of_nonpos
      (by linarith only [e,sq_nonneg ‖B₂.u-B₁.u‖] : inner ℝ B₂.u B₁.u - 1 ≤ 0)]
    linarith only [e,mul_le_mul_of_nonneg_right h (norm_nonneg (B₂.u-B₁.u)),
      norm_nonneg (B₂.u-B₁.u)]
  have l : 25*|inner ℝ (chord B₁ B₂ T) B₁.u| ≤ ‖chord B₁ B₂ T‖ := by
    conv_lhs => rw [chord_affine,inner_add_left,real_inner_smul_left]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ) ≤ 25)).trans ?_
    rw [abs_mul]
    linarith only [a,mul_le_mul_of_nonneg_right t (norm_nonneg (B₂.u-B₁.u)),
      mul_le_mul_of_nonneg_left d (abs_nonneg T),p.large]
  linarith only [l,change u (chord B₁ B₂ T),norm_nonneg (chord B₁ B₂ T)]

end
end Voronoi.Stations
