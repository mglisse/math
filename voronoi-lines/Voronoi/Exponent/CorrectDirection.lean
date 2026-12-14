import Voronoi.Exponent.ReferenceChord

/-!
# Correcting a common direction into the exact chord plane

One matched outer contact bounds the normal component of the
approximate direction. The correction works for all the annuli.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R B : E} {f : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {i j : Finset S.label} {x y : S.label}

variable {J t : ℝ} {M X : E}

theorem Along.adjust (p : Along O T X t μ) (pt : 0 < t)
    (close : ‖T-U‖ ≤ δ) (acc : μ+δ ≤ ε) : Along O U X t ε := by
  have eq : X-O-t • U = X-O-t • T+t • (T-U) := by rw [smul_sub]; abel
  unfold Along
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt]
  unfold Along at p
  linarith only [p,mul_le_mul_of_nonneg_left close pt.le,mul_le_mul_of_nonneg_right acc pt.le]

theorem Along.slant (p : Along O T X t μ) (unit : ‖T‖ = 1) (pt : 0 < t)
    (tiny : μ ≤ 1) (pm : 0 < μ) (pj : 0 < J) (size : 1/J ≤ ‖M‖)
    (bound : |inner ℝ (X-O) M| ≤ ‖X-O‖*μ) :
    |inner ℝ T (Frame.direction M)| ≤ (1+2*J)*μ := by
  have pos := (one_div_pos.mpr pj).trans_le size
  have a := (le_abs_self _).trans ((abs_norm_sub_norm_le (X-O) (t • T)).trans p)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,unit,mul_one] at a
  have h : ‖X-O‖ ≤ 2*t := by linarith only [a,mul_le_mul_of_nonneg_right tiny pt.le]
  have z : |inner ℝ (X-O) (Frame.direction M)| ≤ 2*t*μ*J := by
    rw [Frame.direction,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr pos),
      ← div_eq_inv_mul,div_le_iff₀ pos]
    have big := (div_le_iff₀ pj).mp size
    linarith only [bound,mul_le_mul_of_nonneg_right h pm.le,
      mul_le_mul_of_nonneg_left big (mul_pos pt pm).le]
  have r := (axis_bound (Frame.dir_unit pos) _).trans p
  rw [inner_sub_left,real_inner_smul_left] at r
  apply (mul_le_mul_iff_right₀ pt).mp
  rw [← abs_of_pos pt,← abs_mul,abs_of_pos pt]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp z).1,(abs_le.mp r).2],
    by linarith only [(abs_le.mp z).2,(abs_le.mp r).1]⟩

theorem correct (unit : ‖T‖ = 1) (norm : ‖M‖ = 1)
    (tiny : δ < 1) (slant : |inner ℝ T M| ≤ δ) :
    ∃ U, ‖U‖ = 1 ∧ inner ℝ U M = 0 ∧ ‖T-U‖ ≤ 2*δ := by
  let V := T-(inner ℝ T M) • M
  have shift : ‖T-V‖ ≤ δ := by
    rw [show T-V = (inner ℝ T M) • M from sub_sub_cancel _ _,norm_smul,Real.norm_eq_abs,
      norm,mul_one]
    exact slant
  have a := (abs_norm_sub_norm_le T V).trans shift
  rw [unit] at a
  have pos : 0 < ‖V‖ := by linarith only [tiny,(abs_le.mp a).2]
  refine ⟨_,Frame.dir_unit pos,?_,(norm_sub_le_norm_sub_add_norm_sub T V _).trans ?_⟩
  · rw [Frame.direction,real_inner_smul_left]
    unfold V
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm,one_pow,mul_one,
      sub_self,mul_zero]
  · have eq : V-Frame.direction V = (‖V‖-1) • Frame.direction V := by
      rw [sub_smul,one_smul,← Frame.dir_eq pos]
    rw [eq,norm_smul,Real.norm_eq_abs,Frame.dir_unit pos,mul_one,abs_sub_comm]
    linarith only [a,shift]

theorem Annular.adjust (w : Annular s G O T μ A) (close : ‖T-U‖ ≤ δ) (acc : μ+δ ≤ ε) :
    Annular s G O U ε A := by
  refine ⟨w.start,?_⟩
  intro k e
  obtain ⟨t,h,X,p,a⟩ := w.outer k e
  exact ⟨t,h,X,p.adjust ((A.lo_pos k).trans_le h.1) close acc,a⟩

end Voronoi.Exponent.Local
