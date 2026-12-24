import Voronoi.Bracket.Order

/-!
# An opposite station estimate including the zero direction gap
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}

theorem station (p : 0 ≤ M) (d : 0 < J)
    (x : -P₀ ≤ 4*M*J)
    (y : 4*(-T * J + P₀) ≤ |P₀|+|T| *J) :
    -(10*M) ≤ T := by
  rcases le_total 0 T with h|h
  · linarith only [h,p]
  rw [abs_of_nonpos h] at y
  apply le_of_mul_le_mul_right _ d
  rcases le_total 0 P₀ with z|z
  · rw [abs_of_nonneg z] at y
    linarith only [y,z,mul_nonneg p d.le]
  rw [abs_of_nonpos z] at y
  linarith only [x,y,mul_nonneg p d.le]

theorem inside (p : 0 < r) (v : 0 < α) (w : 0 ≤ W) (x : 0 ≤ σ) (y : σ ≤ 1)
    (l : 100*W ≤ r*α) (d : 100*|s| ≤ r*α) (q : 0 ≤ M)
    (m : α*W ≤ 4*|P₀|) (h : α*σ ≤ 4*((-ε)*ξ))
    (u : |ε| = 1) (k : 1/2 ≤ c) (a : -P₀ ≤ 2*M*((-ε)*ξ))
    (o : σ = 0 → W ≠ 0)
    (t : 2*r*(s*c*ξ+P₀) ≤ (W+|s| *σ)^2) :
    -(10*M) ≤ ε*s := by
  obtain ⟨b,j⟩ := cos v.le x h k
  have z := small p w x y l d m j t
  rw [←flip (show |-ε| = 1 by rw [abs_neg,u]),neg_mul ε s] at z
  have g : 0 ≤ (-ε)*ξ := by linarith only [h,mul_nonneg v.le x]
  have i : -P₀ ≤ 4*M*(c*((-ε)*ξ)) := by
    linarith only [a,mul_le_mul_of_nonneg_right k (mul_nonneg q g)]
  rcases b.eq_or_lt with r|r
  · rw [←r] at i j z
    have e : 0 ≤ P₀ := by linarith only [i]
    rw [abs_of_nonneg e] at z m
    have f : σ = 0 := by
      apply le_antisymm _ x
      exact le_of_mul_le_mul_left (by linarith only [j]) v
    exact (o f (le_antisymm (le_of_mul_le_mul_left
      (by linarith only [z,m]) v) w)).elim
  exact station q r i (by rwa [abs_mul,u,one_mul])

end
end Voronoi.Bracket
