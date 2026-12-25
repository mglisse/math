import Voronoi.PowerBand.Bills

/-!
# Accounting for choices at a marked cell
-/

namespace Voronoi.PowerBand

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

theorem factor (x y z : ℕ) : (x*(y+1)+1)*z ≤ (x+1)*((y+1)*z) := by
  rw [← mul_assoc,Nat.succ_mul x]
  apply Nat.mul_le_mul_right
  omega

theorem bills (d : ℕ) :
    ∃ u, Rate .height 1 u ∧ Subsets.Bill (some d) Powers.test u :=
  PathScales.bills Powers.keep (square_test (χ:=some d))

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ) (p : Rising.Units P c ε η R 1)
include cfg pc p

theorem by_cover :
    ∃ f, Rate .height 1 f ∧ ∀ (S : Sample R3 (some d)) a t l,
      Paths.Group S c R a t → Powers.Cover S t l →
        S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := TopPins.by_paths cfg pc p
  obtain ⟨u,v,h₀⟩ := bills d
  refine ⟨_,(v.add (Rate.const 1)).mul s,?_⟩
  intro S a t l g h
  have h₁ := Powers.Cover.carry h h₀
  exact (y S a t _ g h₁).trans (Nat.mul_le_mul_left _ (factor l (u (levels S.n)) (f (levels S.n))))

end
end Voronoi.PowerBand
