import Voronoi.Density.Rate

/-!
# A barrier for a counting argument based solely on repeated pairs
-/

namespace Voronoi.Density

open Schedules Towers OrderedTriples
open scoped Classical
noncomputable section

variable {d n m k j r : ℕ}

open Filter

/-- Even uniform multiplicity and three acyclic graphs at every cut do not give
a quadratic bound times any fixed power of the inverse Ackermann function. -/
theorem loss (C k : ℕ) :
    ∀ᶠ n in atTop, ∃ N, 3*N ≤ n ∧
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
      (T : Finset (X × Y × Z)) (f : X × Y × Z → ℕ),
      Example X Y Z (2^(rounds n)) N T f ∧
      C * Lower.inverseAckermann n ^ k * n^2 < T.card := by
  filter_upwards [rate (36*C) k,eventually_ge_atTop 3] with n a b
  obtain ⟨N,l,X,Y,Z,H,K,J,T,f,e,g⟩ := size b
  refine ⟨N,l,X,Y,Z,H,K,J,T,f,e,?_⟩
  have r := (Nat.mul_le_mul_right (n^2) a.le).trans_lt g
  rw [mul_assoc 36,mul_assoc 36] at r
  exact Nat.lt_of_mul_lt_mul_left r

end
end Voronoi.Density
