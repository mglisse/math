import Voronoi.Axial.Quadratic

/-!
# Three cuts suffice for a pair of projected intersections
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set Finset

/-- If two monomials come close, every such comparison happens
within constant factors of the first one chosen. -/
theorem apart_cut (A : ℝ) (g : ℝ → ℝ)
    (grow : ∀ t w : ℝ, 0 < t → 100*t ≤ w → 100*|g t| ≤ |g w|) :
    ∃ z : ℝ, ∀ t : ℝ, 0 < t → z ∉ Icc t (10000*t) → Apart A (g t) := by
  by_cases all : ∀ t, 0 < t → Apart A (g t)
  · exact ⟨0,fun t pt _ => all t pt⟩
  have far {t w : ℝ} (pt : 0 < t) (u : ¬ Apart A (g t)) (v : ¬ Apart A (g w)) : w < 100*t := by
    unfold Apart at u v
    push Not at u v
    by_contra! h
    linarith only [grow t w pt h,u.2,v.1]
  push Not at all
  obtain ⟨w,pw,bad⟩ := all
  refine ⟨100*w,?_⟩
  intro t pt free
  by_contra fail
  exact free ⟨(far pw bad fail).le,by linarith only [far pt fail bad]⟩

theorem linear_cut (A B : ℝ) :
    ∃ z : ℝ, ∀ t : ℝ, 0 < t → z ∉ Icc t (10000*t) → Apart A (t*B) := by
  apply apart_cut A (fun t => t*B)
  intro t w pt h
  rw [abs_mul,abs_mul,abs_of_pos pt,abs_of_pos (by linarith only [pt,h] : 0 < w),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem square_cut (A C : ℝ) :
    ∃ z : ℝ, ∀ t : ℝ, 0 < t → z ∉ Icc t (10000*t) → Apart A (t^2*C) := by
  apply apart_cut A (fun t => t^2*C)
  intro t w pt h
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (sq_nonneg w),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have z : t ≤ w := by linarith only [pt,h]
  linarith only [mul_le_mul h z pt.le (pt.le.trans z)]

theorem Apart.mul (h : Apart B (t*C)) (pt : 0 < t) : Apart (t*B) (t^2*C) := by
  rw [pow_two,mul_assoc]
  unfold Apart
  rw [abs_mul,abs_mul,abs_of_pos pt]
  rcases h with h|h
  · exact Or.inl (by linarith only [mul_le_mul_of_nonneg_left h pt.le])
  · exact Or.inr (by linarith only [mul_le_mul_of_nonneg_left h pt.le])

theorem control_cuts (f : Frame E) (i j k l : Site E) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧ ∀ t : ℝ, 0 < t →
      (∀ z ∈ Icc t (10000*t), z ∉ S) → Control f t i j k l := by
  let A := first f (i.p-j.p) (i.u-j.u) (k.p-l.p) (k.u-l.u)
  let B := linear f (i.p-j.p) (i.u-j.u) (k.p-l.p) (k.u-l.u)
  let C := last f (i.p-j.p) (i.u-j.u) (k.p-l.p) (k.u-l.u)
  obtain ⟨x,hx⟩ := linear_cut A B
  obtain ⟨y,hy⟩ := square_cut A C
  obtain ⟨z,hz⟩ := linear_cut B C
  refine ⟨{x,y,z},?_,?_⟩
  · exact (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (by simp)) _)
  intro t pt free
  exact regular pt (hx t pt (fun u => free _ u (by simp))) (hy t pt (fun u => free _ u (by simp)))
    ((hz t pt (fun u => free _ u (by simp))).mul pt)

end
end Voronoi.Axial
