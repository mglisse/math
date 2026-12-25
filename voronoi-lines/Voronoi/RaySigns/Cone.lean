import Voronoi.AngularScale.Terms

/-!
# Forbidding a zero anywhere in a sector
-/

namespace Voronoi.RaySigns

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t s A C : ℝ} {X Y v : E} {p : Polar.Parameters E q}

theorem nonzero (ne : v ≠ 0) (near : |inner ℝ v f.e| ≤ ‖v‖/4)
    (st : f.Stable v t) (pt : 0 < t) (size : t ≤ 1) (low : |x| ≤ t/2) :
    inner ℝ v (f.V t x) ≠ 0 := by
  intro eq
  have g := st.resolve pt.le size low
  rw [eq,abs_zero] at g
  linarith only [g,mul_le_mul_of_nonneg_left near pt.le,mul_pos pt (norm_pos_iff.mpr ne)]

/-- An interpolation from a central unperturbed slope to an observed
slope stays in the same sector, even when the ratio is very large. -/
theorem stay (hθ : θ ∈ Set.Icc A C) (ht : t ∈ Set.Icc A C)
    (pθ : 0 < θ) (u : θ ≤ 1) (w : t ≤ 1) (bound : |x| ≤ t/2) (hs : s ∈ Set.Icc 0 1) :
    (1-s)*θ+s*t ∈ Set.Icc A C ∧ (1-s)*θ+s*t ≤ 1 ∧ |s*x| ≤ ((1-s)*θ+s*t)/2 := by
  have v := sub_nonneg.mpr hs.2
  rw [abs_mul,abs_of_nonneg hs.1]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hθ.1 v,mul_le_mul_of_nonneg_left ht.1 hs.1]
  · linarith only [mul_le_mul_of_nonneg_left hθ.2 v,mul_le_mul_of_nonneg_left ht.2 hs.1]
  · linarith only [mul_le_mul_of_nonneg_left u v,mul_le_mul_of_nonneg_left w hs.1]
  linarith only [mul_le_mul_of_nonneg_left bound hs.1,mul_nonneg v pθ.le]

end
end Voronoi.RaySigns
