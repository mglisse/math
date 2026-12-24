import Voronoi.Axial.Box

/-!
# The middle tie never reaches the boundary of the long strip
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

namespace Box
variable (hB : Box f i j L U η δ α t)
include hB

theorem main_term (hr : L ≤ ρ) (hx : |x| ≤ 100*(α/η)*t)
    (small : η*‖i.p-j.p‖ ≤ 8*δ*U*view f t (i.u-j.u))
    (thin : η*|view f t (i.p-j.p)| ≤ 3*δ*U*t*view f t (i.u-j.u)) :
    |η*(Angular.slice f i ρ t x - Angular.slice f j ρ t x) -
      ρ^2*(η*x)*view f t (i.u-j.u)| ≤ 4*α*ρ^2*t*view f t (i.u-j.u) := by
  let P := hB.outer_pair hr hx
  have v := hB.toPair.toScales.scale hr
  have g : η*‖i.p-j.p‖ + 4*(100*α)*ρ*view f t (i.u-j.u) ≤ 408*α*ρ*view f t (i.u-j.u) := by
    linarith only [small,mul_le_mul_of_nonneg_right v P.positive.le]
  have z := mul_pos (mul_pos (mul_pos hB.alpha P.pr) hB.pt) P.positive
  have w := mul_le_mul_of_nonneg_right hB.tiny (mul_pos P.pr z).le
  have u := mul_le_mul_of_nonneg_left g
    (by have := hB.alpha; have := P.pr; have := hB.pt; positivity : 0 ≤ 8*(100*α)*ρ*t)
  have f₀ := P.affine
  rw [chart] at f₀
  have e : η*|view f t (i.p-j.p)| ≤ 3*α*ρ*t*view f t (i.u-j.u) := by
    linarith only [thin,mul_le_mul_of_nonneg_right v (mul_pos P.pt P.positive).le]
  rw [← abs_of_pos hB.ph,← abs_mul] at e
  have e₀ := mul_le_mul_of_nonneg_left (abs_le.mp e).1 P.pr.le
  have e₁ := mul_le_mul_of_nonneg_left (abs_le.mp e).2 P.pr.le
  unfold Angular.slice
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp f₀).1,u,w,e₀,mul_pos P.pr z],
    by linarith only [(abs_le.mp f₀).2,u,w,e₁,mul_pos P.pr z]⟩

theorem walls (hr : L ≤ ρ)
    (hr₁ : r ∈ Set.Ioo L U) (hy : η*|y| ≤ δ*t)
    (hr₂ : R ∈ Set.Ioo L U) (hs : η*|s| ≤ δ*t)
    (hi : Angular.slice f j r t y < Angular.slice f i r t y)
    (lo : Angular.slice f i R t s < Angular.slice f j R t s) :
    Angular.gap f i j ρ t (-(100*(α/η)*t)) < 0 ∧
      0 < Angular.gap f i j ρ t (100*(α/η)*t) := by
  let P := hB.inner_pair hr₁.1.le hy
  let Q := hB.inner_pair hr₂.1.le hs
  obtain ⟨g,u⟩ := P.squeeze hB.sp hr₁.2.le Q hr₂.2.le
    (by rw [chart]; exact hi.le) (by rw [chart]; exact lo.le)
  have pr := hB.low.trans_le hr
  have w : 0 < 100*(α/η)*t := by have := hB.alpha; have := hB.ph; have := hB.pt; positivity
  have a : η * (100*(α/η)*t) = 100*α*t := by field_simp [hB.ph.ne']
  have v := mul_pos (mul_pos (mul_pos hB.alpha (sq_pos_of_pos pr)) hB.pt) P.positive
  constructor
  · have e := (abs_le.mp (hB.main_term hr (x:=-(100*(α/η)*t))
      (by rw [abs_neg,abs_of_pos w]) g u)).2
    rw [mul_neg,a] at e
    unfold Angular.slice at e
    apply div_neg_of_neg_of_pos _ pr
    apply lt_of_mul_lt_mul_left _ hB.ph.le
    linarith only [e,v]
  · have e := (abs_le.mp (hB.main_term hr (x:=100*(α/η)*t)
      (by rw [abs_of_pos w]) g u)).1
    rw [a] at e
    unfold Angular.slice at e
    apply div_pos _ pr
    apply lt_of_mul_lt_mul_left _ hB.ph.le
    linarith only [e,v]

end Box

end
end Voronoi.Axial
