import Voronoi.TravelTest.Price

/-!
# One exponent and all nonnegative integer weights
-/

namespace Voronoi.TravelTest

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h k B : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {V : ℕ → Motion χ} {E : Finset (S.label × S.label)}

open Tier Towers

theorem room : Room levels :=
  ((Room.var.power (.const 4)).add (.const 1)).mono
    (fun _ => Nat.succ_le_succ (Nat.log_le_self ..))

theorem weighted (χ : Option ℕ) :
    ∃ C : ℕ, ∀ (S : Sample R3 χ) ⦃T : ℝ⦄ ⦃U : R3⦄ ⦃F : S.label → S.label → Prop⦄
      ⦃n : ℕ⦄ ⦃E : Finset (S.label × S.label)⦄,
      Rows S T U F n → (logStar S.n+2)^C ≤ n → (∀ e ∈ E, F e.1 e.2) →
      Timeline.Cheap E (2^((logStar S.n+2)^C)) := by
  obtain ⟨f,g,l,b,a⟩ := travel χ
  have t : Rate .height 1 (fun h => Orders.density (g (levels h))) :=
    (Rate.const 2).mul ((b.input room).mul (.const _))
  obtain ⟨C,y⟩ := MovingPairs.together (l.input room) t
  refine ⟨C,?_⟩
  intro S T U F n E u m sub p
  have i := a (levels S.n) S T U F (u.shrink ((y S.n).1.trans m))
  exact (Orders.cheap i S.rank_size sub p).trans (Nat.mul_le_mul_right _ (y S.n).2)

end
end Voronoi.TravelTest
