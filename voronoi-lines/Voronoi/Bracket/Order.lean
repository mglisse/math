import Voronoi.Bracket.Error

/-!
# The signed lower bound obtained at either bracketing ball
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}

theorem cos (x : 0 ≤ α) (y : 0 ≤ σ) (v : α*σ ≤ 4*ξ) (d : 1/2 ≤ c) :
    0 ≤ c*ξ ∧ α*σ ≤ 8*(c*ξ) := by
  have t := mul_nonneg x y
  have w : 0 ≤ ξ := by linarith only [v,t]
  exact ⟨mul_nonneg (by linarith only [d]) w,by
    linarith only [v,mul_le_mul_of_nonneg_right d w]⟩

theorem flip (x : |ε| = 1) (s c ξ : ℝ) :
    (ε*s)*(c*(ε*ξ)) = s*c*ξ := by
  rcases Arena.signs x with rfl|rfl <;> ring

theorem outside (p : 0 < r) (v : 0 < α) (w : 0 ≤ W) (x : 0 ≤ σ) (y : σ ≤ 1)
    (l : 100*W ≤ r*α) (d : 100*M ≤ r*α) (g : |s| ≤ M)
    (m : α*W ≤ 4*|P₀|) (h : α*σ ≤ 4*(ε*ξ))
    (u : |ε| = 1) (k : 1/2 ≤ c)
    (t : 2*r*(s*c*ξ+ -P₀) ≤ (W+|s| *σ)^2) :
    -P₀ ≤ 2*M*(c*(ε*ξ)) := by
  obtain ⟨a,b⟩ := cos v.le x h k
  have z := small p w x y l (s:=s) (by linarith only [d,g])
    (P₀:=-P₀) (by rwa [abs_neg]) b t
  rw [←flip u,abs_neg] at z
  have q : -(ε*s) ≤ |s| := by simpa only [abs_mul,u,one_mul] using neg_le_abs (ε*s)
  rcases le_total 0 P₀ with o|o
  · linarith only [o,mul_nonneg ((abs_nonneg s).trans g) a]
  rw [abs_of_nonpos o] at z
  linarith only [z,mul_le_mul_of_nonneg_right g a,mul_le_mul_of_nonneg_right q a,
    mul_nonneg (abs_nonneg s) a]

end
end Voronoi.Bracket
