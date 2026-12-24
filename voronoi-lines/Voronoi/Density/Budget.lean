import Voronoi.Density.Scale

/-!
# Rounding up to half of the label budget
-/

namespace Voronoi.Density

open Schedules Towers OrderedTriples
open scoped Classical
noncomputable section

variable {d n m k j r : ℕ}

theorem multiples (p : 0 < m) (b : 3*m ≤ n) :
    ∃ k, 0 < k ∧ 3*(m*k) ≤ n ∧ n < 6*(m*k) := by
  have g : 0 < 3*m := by omega
  let k := n / (3*m)
  have f : 0 < k := Nat.div_pos b g
  have t := Nat.lt_mul_div_succ n g
  rw [mul_add,mul_one,mul_assoc] at t
  refine ⟨k,f,?_,?_⟩
  · rw [←mul_assoc]
    exact Nat.mul_div_le _ _
  · have s := Nat.le_mul_of_pos_right m f
    change n < 3*(m*k)+3*m at t
    omega

theorem budget (p : 3 ≤ n) :
    ∃ N, 3*N ≤ n ∧ n < 6*N ∧
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
      (T : Finset (X × Y × Z)) (f : X × Y × Z → ℕ),
      Example X Y Z (2^(rounds n)) N T f := by
  obtain ⟨k,g,a,b⟩ := multiples (block_pos _) (fits p)
  exact ⟨_,a,b,full (rounds n) k g⟩

end
end Voronoi.Density
