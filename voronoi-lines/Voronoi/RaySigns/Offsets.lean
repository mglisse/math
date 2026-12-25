import Voronoi.RaySigns.Stations

/-!
# The second recorded sign when one offset dominates
-/

namespace Voronoi.RaySigns

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t s A C : ℝ} {X Y v : E} {p : Polar.Parameters E q}

variable {B' : α → Site E}

theorem offsets (a₀ : Small f (L i) p.ε (4*(A/2)))
    (b₀ : Small f (L j) p.ε (4*(A/2))) (far : 2*‖(L i).p‖ < ‖(L j).p‖)
    (st : ∀ t ∈ Set.Icc (A/2) (p.L*C), f.Stable ((L j).p-(L i).p) t)
    (pA : 0 < A) (w : Polar.Window B' f p A C a b X) :
    0 ≤ inner ℝ ((L j).p-(L i).p) X ↔ 0 < P f L (4*(A/2)) i j := by
  have ne : (L j).p ≠ (L i).p := by
    intro eq
    rw [eq] at far
    linarith only [norm_nonneg (L i).p,far]
  refine central (sub_ne_zero.mpr ne) ?_ st pA w
  rw [inner_sub_left]
  refine (abs_sub ..).trans ?_
  have l := (low_off a₀).trans (mul_le_mul_of_nonneg_right p.tiny (norm_nonneg _))
  have r := (low_off b₀).trans (mul_le_mul_of_nonneg_right p.tiny (norm_nonneg _))
  linarith only [l,r,far,norm_nonneg (L i).p,norm_sub_norm_le (L j).p (L i).p]

end
end Voronoi.RaySigns
