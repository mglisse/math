import Voronoi.PowerRows.Triple
import Voronoi.Tilted.Count

/-!
# A small direction gap with no direct width bound
-/

namespace Voronoi.PowerRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

open Tilted

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ) (p : Rising.Units P c ε η R 1)
include cfg pc p

theorem last :
    ∃ f, Rate .height 1 f ∧ ∀ n : ℕ, 1 ≤ n → Guard.Pays (χ:=some d) (Tilted.Last n c R) (fun l => Tilted.fee n*f l) := by
  obtain ⟨f,s,y⟩ := PowerBand.by_cover cfg pc p
  refine ⟨_,(Tier.Rate.const 2000).mul s,?_⟩
  rintro n k S ⟨h,a,t,g⟩
  have v := h.cover k g (by linarith only [p.narrow])
  refine (y S a t _ g v).trans (Nat.mul_le_mul_left _ ?_)
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (comparison _)

end
end Voronoi.PowerRows
