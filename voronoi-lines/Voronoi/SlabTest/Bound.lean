import Voronoi.SlabTest.Count
import Voronoi.MovingPairs.Exponents

/-!
# Uniform bounds as functions of the number of lines
-/

namespace Voronoi.SlabTest

open Finset SpatialTree Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies TwoScales Early RowPlanes Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {p : Early.Visit S f U l good x y}
variable {d b₀ : ℕ}
variable {P₀ : Policy χ} {x₀ y₀ g₀ : ℕ → ℕ}

open Towers

theorem Policy.estimate (P₀ : Policy χ) :
    ∃ C : ℕ, ∀ N, P₀.need (levels N) ≤ (logStar N+2)^C ∧
      P₀.cost (levels N) ≤ 2^((logStar N+2)^C) := by
  have room : Tier.Room levels := ((Tier.Room.var.power (.const 4)).add (.const 1)).mono
    (fun _ => Nat.succ_le_succ (Nat.log_le_self ..))
  exact MovingPairs.together (P₀.short.input room) (P₀.cheap.input room)

theorem Policy.large (P₀ : Policy χ) :
    ∃ C : ℕ, ∀ N D q B, P₀.length D q (levels N) ≤
      (logStar N+2)^C * ((2*q+1)*(4*D+1)) ∧
      P₀.total B (levels N) ≤ max (2^((logStar N+2)^C)) B := by
  obtain ⟨C,h⟩ := P₀.estimate
  exact ⟨C,fun N _ _ _ =>
    ⟨Nat.mul_le_mul_right _ (h N).1,max_le_max (h N).2 le_rfl⟩⟩

end
end Voronoi.SlabTest
