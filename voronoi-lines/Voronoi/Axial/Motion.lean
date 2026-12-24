import Voronoi.Axial.Walls
import Voronoi.Axial.Alignment

/-!
# Only transverse foot coordinates enter the speed estimate
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

namespace Close
variable (C₀ : Close f t ρ η ε i) (S : Strip t ρ s η ε)
include C₀ S

theorem foot_component (unit : ‖u‖ = 1) (perp : inner ℝ f.e u = 0) :
    |inner ℝ (i.foot (point f t ρ s)) u| ≤ 4*ε*ρ*t := by
  have a := abs_real_inner_le_norm (drift f i s) u
  have b := abs_real_inner_le_norm (i.u-f.e) u
  rw [unit,mul_one] at a
  rw [inner_sub_left,perp,sub_zero,unit,mul_one] at b
  have d := mul_le_mul (C₀.shift_small S) (b.trans (C₀.near.trans S.small)) (abs_nonneg _)
    (by have := S.pe; have := S.pr; have := S.pt; positivity)
  have w := mul_le_mul_of_nonneg_right S.tiny (mul_pos (mul_pos S.pe S.pr) S.pt).le
  have ident : inner ℝ (i.foot (point f t ρ s)) u =
      shift f t ρ s i * inner ℝ i.u u - inner ℝ (drift f i s) u := by
    simp only [Site.foot,shift,drift,Site.atStation,inner_add_left,inner_sub_left,
      real_inner_smul_left,perp]
    ring
  rw [ident]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  linarith only [a,C₀.drift_small S,d,w,mul_pos (mul_pos S.pe S.pr) S.pt]

end Close

namespace Box
variable (hB : Box f i j L U η δ α t)
include hB

theorem projection (hr : L ≤ ρ) (hx : |x| ≤ 100*(α/η)*t)
    (unit : ‖u‖ = 1) (perp : inner ℝ f.e u = 0) :
    |inner ℝ (Flow.field i j (ρ • f.V t x)) u - 2*inner ℝ (ρ • f.V t x) u| ≤ 800*α*ρ*t := by
  let P := hB.outer_pair hr hx
  have a := P.hi.foot_component P.toStrip unit perp
  have b := P.lo.foot_component P.toStrip unit perp
  rw [chart,abs_le] at a b
  rw [Flow.field,Site.residual,Site.residual,inner_add_left,inner_sub_left,inner_sub_left,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem acute (G : Box f k l L U η δ α t) (reg : Control f t i j k l)
    (hr : L ≤ ρ) (hx : |x| ≤ 100*(α/η)*t)
    (ij : i.score (ρ • f.V t x) = j.score (ρ • f.V t x))
    (kl : k.score (ρ • f.V t x) = l.score (ρ • f.V t x)) :
    let X := ρ • f.V t x
    0 < inner ℝ (i.foot X - j.foot X) (k.foot X - l.foot X) := by
  have e := reg.acute (hB.outer_pair hr hx) (G.outer_pair hr hx)
    (by rw [chart]; exact ij) (by rw [chart]; exact kl)
  rw [chord,chord,chart] at e
  exact e

end Box

end
end Voronoi.Axial
