import Voronoi.AngleRules.Larger

/-!
# Using heights in the units of the offset comparison
-/

namespace Voronoi.AngleRules

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale OffsetRules
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d i j h l y z x : α} {F G : α → α → Prop}
variable {W : Finset (α × α)} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X w : α → α → ℝ}

namespace Trial
variable (s : Trial W F f L ε K θ H X)
include s

theorem compare_iff {a b : ℝ} :
    ε*a*θ ≤ K*(ε*b*θ) ↔ a ≤ K*b := by
  rw [show K*(ε*b*θ) = ε*(K*b)*θ by ring]
  exact (mul_le_mul_iff_left₀ s.pos).trans (mul_le_mul_iff_right₀ s.basic.pos)

theorem translate (xb : (x,b) ∈ W) (yd : (y,d) ∈ W) (r : i = y ∨ i = d)
    (u : statistic f L θ x < statistic f L θ i)
    (v : statistic f L θ i < statistic f L θ b) (p : offset L i ≤ K*(ε*H x b*θ)) :
    ε*H y d*θ ≤ K*(ε*H x b*θ) := by
  have m := s.basic.allowed s.pos (s.center (s.sub xb)).pos
  have t := mul_le_mul_of_nonneg_right s.basic.large
    (mul_pos (mul_pos s.basic.pos (s.center (s.sub xb)).pos) s.pos).le
  apply s.compare_iff.mpr
  apply s.middle (s.sub xb) (s.sub yd) r u v
  unfold jump at m t
  unfold offset at p
  linarith only [p,m,t,mul_pos (mul_pos s.basic.pos (s.center (s.sub xb)).pos) s.pos]

end Trial

end
end Voronoi.AngleRules
