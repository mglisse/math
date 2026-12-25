import Voronoi.RaySigns.Center

/-!
# The observation measuring a comparison can come from another edge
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

theorem stations (a₀ : Small f (L i) p.ε (4*(A/2)))
    (b₀ : Small f (L j) p.ε (4*(A/2))) (ne : (L j).u ≠ (L i).u)
    (st : ∀ t ∈ Set.Icc (A/2) (p.L*C), f.Stable ((L j).u-(L i).u) t)
    (pA : 0 < A) (w : Polar.Window B' f p A C a b X) :
    (L i).station X ≤ (L j).station X ↔
      statistic f L (4*(A/2)) i < statistic f L (4*(A/2)) j := by
  have v := du_e b₀ a₀
  have small := v.trans (mul_le_mul_of_nonneg_right p.tiny (norm_nonneg _))
  have g := central (sub_ne_zero.mpr ne) (small.trans (by
    linarith only [norm_nonneg ((L j).u-(L i).u)])) st pA w
  rw [inner_sub_left,inner_sub_left,sub_nonneg,sub_pos] at g
  exact g

end
end Voronoi.RaySigns
