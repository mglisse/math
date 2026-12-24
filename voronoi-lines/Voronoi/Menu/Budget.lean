import Voronoi.Menu.Cost

/-!
# Normalizing all list prices by the weight of all constraints
-/

namespace Voronoi.Menu

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α β κ ι : Type} {n m k b r C D M L : ℕ}
variable {v : β → α} {x : α} {e : β} {i j t : ι} {z : κ}

variable [Fintype ι] [LinearOrder ι]
variable {ask : Atom κ β ι → Atom κ β ι → Prop}
variable {P : α → Finset ι} {A : β → Finset ι} {R : Finset κ}

variable [Fintype β]
variable {w : α → ι → ℝ}

variable [Fintype α]

def Plans.entry (M : ℕ) (J : Plans v ask) : Option (α × ι) → ℝ
  | none => J.total
  | some (x,t) => M * J.load x t

theorem scalar (J : Plans v ask) (w : α → ι → ℝ) (s : ℝ) :
    J.cost (fun x t => s*w x t) = s * J.cost w := by
  simp only [Plans.cost,mul_sum,mul_assoc]

theorem weighted (h : Contract v ask M D) {u : Option (α × ι) → ℝ}
    (p : ∀ a, 0 ≤ u a) :
    ∃ J : Plans v ask, (∑ a, u a * J.entry M a) ≤
      ((4*D+2) * (M:ℝ)) * ∑ a, u a := by
  let Z := ∑ a, u a
  let w (x) (i) := u (some (x,i))
  have small (a) : u a ≤ Z := single_le_sum (f:=u) (fun i _ => p i) (mem_univ _)
  have nn : 0 ≤ Z := (p _).trans (small none)
  obtain ⟨J,g⟩ := priced (w:=fun x i => ((M:ℝ)/Z) * w x i) h
    (fun _ _ => mul_nonneg (div_nonneg (by positivity) nn) (p _))
  refine ⟨J,?_⟩
  change _ ≤ _ * Z
  rcases nn.eq_or_lt with z|z
  · have eq (a) : u a = 0 := le_antisymm ((small a).trans_eq z.symm) (p _)
    simp [eq,← z]
  rw [scalar,scaled_weight] at g
  have y := mul_le_mul_of_nonneg_left g nn
  have k : Z * ((M:ℝ)/Z) = M := mul_div_cancel₀ _ z.ne'
  rw [mul_add,mul_add,mul_left_comm Z _ (_ * weightOf w),← mul_assoc Z _ (J.cost w),
    ← mul_assoc Z _ (weightOf w),k] at y
  have b : weightOf w ≤ Z := by
    unfold Z
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    exact le_add_of_nonneg_left (p _)
  have e : (∑ a, u a * J.entry M a) = u none * J.total + M * J.cost w := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [Plans.entry,Plans.cost,mul_sum,w,mul_left_comm (M:ℝ)]
  rw [e]
  linarith only [y,mul_le_mul_of_nonneg_right (small none) (Nat.cast_nonneg (α:=ℝ) J.total),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2*D+2)*(M:ℝ))]

end
end Voronoi.Menu
