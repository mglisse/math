import Voronoi.Exponent.Angular

/-!
# A strip with long axis in the common direction
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- Projection on the chosen viewing vector in the plane normal to the axis. -/
def view (f : Frame E) (t : ℝ) (u : E) := inner ℝ u f.N + t * inner ℝ u f.T

theorem view_eq (f : Frame E) (t : ℝ) (u : E) : view f t u = inner ℝ u (f.V t 0) := by
  simp [view,Frame.dotV]

theorem view_sub (f : Frame E) (t : ℝ) (u v : E) :
    view f t (u-v) = view f t u - view f t v := by
  simp only [view_eq,inner_sub_left]

theorem view_move (f : Frame E) (t : ℝ) (u p : E) (s : ℝ) :
    view f t (p + s • u) = view f t p + s * view f t u := by
  simp only [view_eq,inner_add_left,real_inner_smul_left]

theorem view_flip (f : Frame E) (t : ℝ) (v : E) : view f t (-v) = -view f t v := by
  rw [view_eq,view_eq,inner_neg_left]

theorem transverse (f : Frame E) (t : ℝ) (p : E) (b : t ≤ 1) (a : 0 ≤ t) :
    ‖p‖ ≤ |view f t p| + 2 * |inner ℝ p f.T| + |inner ℝ p f.e| := by
  have h := abs_sub (view f t p) (t * inner ℝ p f.T)
  unfold view at h
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg a] at h
  unfold view
  linarith only [f.norm_bound p,h,mul_le_mul_of_nonneg_right b (abs_nonneg (inner ℝ p f.T))]

/-- At height ρ, the transverse error caused by the axial station s is
controlled by η times its absolute value. No lower bound on η is needed. -/
structure Strip (t ρ s η ε : ℝ) : Prop where
  pt : 0 < t
  ht : t ≤ 1
  pr : 0 < ρ
  ph : 0 < η
  small : η ≤ ε
  tiny : ε ≤ 1/100000000
  narrow : η * |s| ≤ ε*ρ*t

structure Close (f : Frame E) (t ρ η ε : ℝ) (i : Site E) : Prop where
  near : ‖i.u-f.e‖ ≤ η
  tilt : |inner ℝ i.u f.N| ≤ ε*t
  offset : ‖i.p‖ ≤ ε*ρ*t

structure Pair (f : Frame E) (t ρ s η ε : ℝ) (i j : Site E) : Prop extends Strip t ρ s η ε where
  hi : Close f t ρ η ε i
  lo : Close f t ρ η ε j
  stable : f.Stable (i.u-j.u) t
  positive : 0 < view f t (i.u-j.u)

def point (f : Frame E) (t ρ s : ℝ) := ρ • f.V t 0 + s • f.e
def drift (f : Frame E) (i : Site E) (s : ℝ) := s • f.e - i.atStation s
def shift (f : Frame E) (t ρ s : ℝ) (i : Site E) := i.station (point f t ρ s) - s
def gap (i j : Site E) (s : ℝ) := i.atStation s - j.atStation s
def chord (f : Frame E) (t ρ s : ℝ) (i j : Site E) :=
  i.foot (point f t ρ s) - j.foot (point f t ρ s)

theorem gap_eq (i j : Site E) (s : ℝ) : gap i j s = (i.p-j.p)+s • (i.u-j.u) := by
  unfold gap Site.atStation
  module

theorem Strip.pe (h : Strip t ρ s η ε) : 0 < ε := h.ph.trans_le h.small

theorem Close.thin (u : Close f t ρ η ε i) (h : η ≤ ε) : Angular.Small f i ε t :=
  ⟨u.near.trans h,u.tilt⟩

namespace Pair
variable (P : Pair f t ρ s η ε i j)
include P

theorem spread : t*‖i.u-j.u‖ ≤ 3*view f t (i.u-j.u) := by
  have w : Angular.Window ε t 0 :=
    ⟨P.toStrip.pe.le,by linarith only [P.tiny],P.pt,P.ht,
      by rw [abs_zero]; exact mul_nonneg P.toStrip.pe.le P.pt.le⟩
  have z := Angular.spread (P.hi.thin P.small) (P.lo.thin P.small) w P.stable
  rw [← view_eq,abs_of_pos P.positive] at z
  exact z

theorem axis : |inner ℝ (i.u-j.u) f.e| ≤ η*‖i.u-j.u‖ :=
  Angular.du_e (t:=ε*t/η)
    ⟨P.hi.near,by rw [mul_div_cancel₀ _ P.ph.ne']; exact P.hi.tilt⟩
    ⟨P.lo.near,by rw [mul_div_cancel₀ _ P.ph.ne']; exact P.lo.tilt⟩

end Pair

end
end Voronoi.Axial
