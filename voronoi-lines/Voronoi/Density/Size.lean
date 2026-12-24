import Voronoi.Density.Budget

/-!
# Explicit triple count for every label budget
-/

namespace Voronoi.Density

open Schedules Towers OrderedTriples
open scoped Classical
noncomputable section

variable {d n m k j r : ℕ}

theorem enough (g : n < 6*m) (p : 0 < d) :
    d * n^2 < 36 * (d*m^2) := by
  have a : n^2 < (6*m)^2 := Nat.pow_lt_pow_left g (by decide)
  rw [mul_pow,show (6:ℕ)^2 = 36 by decide] at a
  rw [mul_left_comm 36 d]
  exact Nat.mul_lt_mul_of_pos_left a p

theorem size (p : 3 ≤ n) :
    ∃ N, 3*N ≤ n ∧
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
      (T : Finset (X × Y × Z)) (f : X × Y × Z → ℕ),
      Example X Y Z (2^(rounds n)) N T f ∧
      2^(rounds n) * n^2 < 36 * T.card := by
  obtain ⟨N,l,h,X,Y,Z,H,K,J,T,f,e⟩ := budget p
  refine ⟨N,l,X,Y,Z,H,K,J,T,f,e,?_⟩
  rw [e.total]
  exact enough h (Nat.pow_pos (by decide))

end
end Voronoi.Density
