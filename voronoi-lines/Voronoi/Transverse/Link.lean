import Voronoi.Transverse.Compare

/-!
# Coupling different pairs through a mark of minimum mass
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b q a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {w z : S.label}

/-- Reverse the two comparisons of a winning foot with a competitor.
The offset difference is multiplied by the difference of the views. -/
theorem sum_square (h : Pose S i) (k : Pose S j)
    (hx : x ∈ i) (hz : z ∈ j) (p : S.d i ≤ S.d j)
    (mx : ‖(S.L x).p‖ ≤ S.d i) (mz : ‖(S.L z).p‖ ≤ S.d i) :
    ‖S.X i‖ * (aim S i z)^2 + ‖S.X j‖ * (aim S j x)^2 ≤
      50000 * (mass S i+mass S j)+4*S.d i*‖view S i-view S j‖ := by
  have a := h.power hx mz
  have b := k.power hz (mx.trans p)
  rw [← neg_sub,inner_neg_left] at a
  linarith only [a,b,error _ _ (view S i) (view S j) mx mz]

structure Link (S : Sample R3) (i j : Finset S.label) (x y w z : S.label)
    (K η ε B : ℝ) : Prop where
  plan : Ratios K η ε B
  first : Reading S i x y K η ε
  last : Reading S j w z K η ε
  cap : ‖view S i-view S j‖ ≤ 1
  order : S.d i ≤ S.d j
  bound : mass S j ≤ B*mass S i
  common : ∀ l, l = w ∨ l = z → ‖(S.L l).p‖ ≤ S.d i

namespace Link
variable (h : Link S i j x y w z K η ε B)
include h

theorem bp : 0 < B := lt_of_lt_of_le one_pos h.plan.big

theorem short : aperture S j ≤ B*aperture S i := by
  apply le_of_mul_le_mul_left _ h.first.pose.pd
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_right h.order h.last.pose.ap.le).trans h.bound

theorem joint {l a} (hl : l = x ∨ l = y) (ha : a = w ∨ a = z) :
    ‖S.X i‖ * (aim S i a)^2 + ‖S.X j‖ * (aim S j l)^2 ≤
      100000 * B * mass S i + 4*S.d i*‖view S i-view S j‖ := by
  have le : ε ≤ 1 := by linarith only [h.plan.thin,h.plan.small]
  have u := (h.first.base l hl).trans (mul_le_of_le_one_left h.first.pose.pd.le le)
  refine (sum_square h.first.pose h.last.pose (h.first.hit.mem_of hl)
    (h.last.hit.mem_of ha) h.order u (h.common _ ha)).trans ?_
  linarith only [h.bound,le_mul_of_one_le_left h.first.pose.ma.le h.plan.big]

theorem tilt {a} (ha : a = w ∨ a = z) :
    (aim S i a)^2 ≤ 100000*B*aperture S i^2 +
      4*aperture S i*‖view S i-view S j‖ := by
  apply le_of_mul_le_mul_left _ h.first.pose.length
  have b : ‖S.X i‖*aperture S i^2 = mass S i := by
    rw [sq,← mul_assoc,h.first.pose.spread,mass]
  rw [mul_add,mul_left_comm,b,← mul_assoc ‖S.X i‖ (4*_),mul_left_comm ‖S.X i‖,
    h.first.pose.spread]
  linarith only [h.joint (.inl rfl) ha,mul_nonneg h.last.pose.length.le (sq_nonneg (aim S j x))]

theorem via (q : ℝ) (left : aim S i w ≤ q) (right : aim S i z ≤ q) :
    ‖view S i-view S j‖ ≤ K*(2*q+402*B*aperture S i) := by
  apply (h.last.transverse _ _ h.first.pose.unit h.last.pose.unit h.cap).trans
  apply mul_le_mul_of_nonneg_left _ h.plan.pk.le
  change aim S i w+aim S i z+aim S j w+aim S j z ≤ _
  linarith only [left,right,h.last.pose.projection h.last.hit.left,
    h.last.pose.projection h.last.hit.right,h.short]

end Link

end
end Voronoi.Transverse
