import Voronoi.Lengths.Count
import Voronoi.AccountRows.Count
import Voronoi.PowerRows.Gaps
import Voronoi.PowerRange.Transfer

/-!
# Paying once for the residue classes
-/

namespace Voronoi.LengthRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers Lengths
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ) (p : Rising.Units P c ε η R 1)
include cfg pc p

theorem last :
    ∃ f, Rate .height 1 f ∧ ∀ n : ℕ, Guard.Pays (χ:=some d) (Lengths.Last n c R)
      (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := AccountRows.count cfg pc p
  refine ⟨_,(Rate.const 4592).mul s,?_⟩
  intro n S h
  have cost : Guard.Pays (χ:=some d) (Lengths.Last n c R) (fun l => Lengths.tags n*f l) := by
    apply (y (Lengths.exponent n)).layers (fun _ => Lengths.tags n)
    rintro T ⟨a,t,d⟩
    exact Lengths.classes d
  refine (cost S h).trans (Nat.mul_le_mul_left _ ?_)
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Lengths.last _)

end
end Voronoi.LengthRows
