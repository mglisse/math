import Voronoi.Axial.View

/-!
# Directions and offsets away from their exceptional slopes
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- A fixed accuracy used only in the station comparisons. -/
def tol : ℝ := 1/1000000

structure Sight (f : Frame E) (i j : Site E) (t : ℝ) : Prop where
  pt : 0 < t
  top : t ≤ 1
  left : Angular.Small f i tol t
  right : Angular.Small f j tol t
  slope : f.Stable (j.u-i.u) t
  pos : 0 < view f t (j.u-i.u)

/-- A vector perpendicular to a tested line has a controlled axial component. -/
theorem transverse (near : ‖j.u-f.e‖ ≤ tol) (e : inner ℝ p j.u = 0)
    (a : f.Stable p t) (b : 0 < t) (c : t ≤ 1) : t*‖p‖ ≤ 3*|view f t p| := by
  have small := (abs_real_inner_le_norm p (j.u-f.e)).trans
    (mul_le_mul_of_nonneg_left near (norm_nonneg _))
  rw [inner_sub_right,e,zero_sub,abs_neg] at small
  have l := a.resolve b.le c (x:=0) (by rw [abs_zero]; positivity)
  rw [← view_eq] at l
  have h := mul_le_mul_of_nonneg_left small b.le
  unfold tol at h
  linarith only [h,l,mul_nonneg b.le (norm_nonneg p)]

theorem error (w : |x| ≤ tol*t) (size : t*‖p‖ ≤ 3*|view f t p|) :
    |inner ℝ p (f.V t x) - view f t p| ≤ |view f t p|/100 := by
  have u := abs_real_inner_le_norm p f.e
  rw [f.norme,mul_one] at u
  rw [f.dotV,show view f t p = inner ℝ p f.N + t * inner ℝ p f.T from rfl,
    add_sub_cancel_left,abs_mul]
  have h := mul_le_mul w u (abs_nonneg _) ((abs_nonneg _).trans w)
  unfold tol at h
  unfold view at size
  linarith only [h,size,abs_nonneg (inner ℝ p f.N + t * inner ℝ p f.T)]

namespace Sight
variable (h : Sight f i j t)
include h

theorem spread : t*‖j.u-i.u‖ ≤ 3*view f t (j.u-i.u) := by
  have win : Angular.Window tol t 0 :=
    ⟨by norm_num [tol],by norm_num [tol],h.pt,h.top,by rw [abs_zero]; exact mul_nonneg (by norm_num [tol]) h.pt.le⟩
  have g := Angular.spread h.right h.left win h.slope
  rwa [← view_eq,abs_of_pos h.pos] at g

theorem upper : view f t (j.u-i.u) ≤ t := by
  have z : |(0:ℝ)| ≤ tol*t := by rw [abs_zero]; have := h.pt; unfold tol; positivity
  have u := h.left.atV h.pt.le z
  have v := h.right.atV h.pt.le z
  rw [view_eq,inner_sub_left]
  unfold tol at u v
  linarith only [(abs_le.mp u).1,(abs_le.mp v).2,h.pt]

theorem actual (w : |x| ≤ tol*t) :
    view f t (j.u-i.u)/2 ≤ inner ℝ (j.u-i.u) (f.V t x) ∧
    inner ℝ (j.u-i.u) (f.V t x) ≤ 2*view f t (j.u-i.u) := by
  have u := h.spread
  have e := error w (p:=j.u-i.u) (f:=f) (by rw [abs_of_pos h.pos]; exact u)
  rw [abs_of_pos h.pos,abs_le] at e
  constructor <;> linarith only [e.1,e.2,h.pos]

end Sight

end
end Voronoi.Departure
