import Voronoi.PowerBand.Cover

/-!
# Charging each range index once
-/

namespace Voronoi.PowerBand

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ) (p : Rising.Units P c ε η R 1)
include cfg pc p

theorem framed :
    ∃ f, Rate .height 1 f ∧ ∀ (S : Sample R3 (some d)) m, Flight.Framed (Powers.Law m) c R S →
      S.M.card ≤ (support S.M).card * ((m+1)*f (levels S.n)) := by
  obtain ⟨f,s,d⟩ := by_cover cfg pc p
  refine ⟨_,(Rate.const 2000).mul s,?_⟩
  rintro S m ⟨⟨a₀,h⟩,a,t,U,G,_⟩
  refine (d S a t _ G (h.cover G.toMeasurements)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  unfold Powers.shades
  omega

end
end Voronoi.PowerBand
