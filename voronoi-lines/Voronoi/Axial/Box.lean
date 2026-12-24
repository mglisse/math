import Voronoi.Axial.Sweep
import Voronoi.Exponent.AngularFlow

/-!
# Long angular strips across a range of heights
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

theorem chart (f : Frame E) (t ρ x : ℝ) : point f t ρ (ρ*x) = ρ • f.V t x := by
  unfold point Frame.V
  module

structure Box (f : Frame E) (i j : Site E) (L U η δ α t : ℝ) : Prop
    extends Angular.Pair f i j L U δ α t where
  ph : 0 < η
  cap : η ≤ δ
  ni : ‖i.u-f.e‖ ≤ η
  nj : ‖j.u-f.e‖ ≤ η
  tiny : 100*α ≤ 1/100000000

namespace Box
variable (hB : Box f i j L U η δ α t)
include hB

theorem alpha : 0 < α := hB.toPair.toScales.ap

theorem delta : δ ≤ 100*α := by linarith only [hB.le,hB.alpha]

theorem width (hx : η*|x| ≤ δ*t) : |x| < 100*(α/η)*t := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,lt_div_iff₀ hB.ph]
  linarith only [hx,mul_le_mul_of_nonneg_right hB.le hB.pt.le,mul_pos hB.alpha hB.pt]

theorem make (hr : L ≤ ρ) (hδ : δ ≤ ε) (he : ε ≤ 100*α)
    (hx : η*|x| ≤ ε*t) : Pair f t ρ (ρ*x) η ε i j := by
  have p := hB.low.trans_le hr
  have g : δ*L*t ≤ ε*ρ*t := mul_le_mul_of_nonneg_right
    (mul_le_mul hδ hr hB.low.le (hB.pos.trans_le hδ).le) hB.pt.le
  refine ⟨⟨hB.pt,hB.ht,p,hB.ph,hB.cap.trans hδ,he.trans hB.tiny,?_⟩,
    ⟨hB.ni,hB.si.tilt.trans (mul_le_mul_of_nonneg_right hδ hB.pt.le),hB.pi.trans g⟩,
    ⟨hB.nj,hB.sj.tilt.trans (mul_le_mul_of_nonneg_right hδ hB.pt.le),hB.pj.trans g⟩,
    hB.su,by rw [view_eq]; exact hB.order⟩
  rw [abs_mul,abs_of_pos p]
  linarith only [mul_le_mul_of_nonneg_left hx p.le]

theorem inner_pair (hr : L ≤ ρ) (hx : η*|x| ≤ δ*t) :
    Pair f t ρ (ρ*x) η δ i j := hB.make hr le_rfl hB.delta hx

theorem outer_pair (hr : L ≤ ρ) (hx : |x| ≤ 100*(α/η)*t) :
    Pair f t ρ (ρ*x) η (100*α) i j := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hB.ph,mul_comm |x|] at hx
  exact hB.make hr hB.delta le_rfl hx

theorem up (hr : L ≤ ρ) :
    Crossing.Up (fun v => Angular.slice f i ρ t v - Angular.slice f j ρ t v)
      (-(100*(α/η)*t)) (100*(α/η)*t) := by
  refine ⟨(continuous_iff_continuousAt.mpr fun v =>
    (Angular.slice_deriv i j f ρ t v).continuousAt).continuousOn,?_⟩
  intro v hv zero
  have p := hB.outer_pair hr (abs_le.mpr hv)
  have w := p.up hB.sp (by rw [chart]; exact sub_eq_zero.mp zero)
  rw [chord,chart] at w
  exact ⟨_,mul_pos p.pr ((half_pos (mul_pos p.pr p.positive)).trans w),
    Angular.slice_deriv i j f ρ t v⟩

end Box

end
end Voronoi.Axial
