import Voronoi.LongCore.Marks

/-!
# A single exponential uniform over smaller samples
-/

namespace Voronoi.RadiusBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R : ℝ}

theorem cover (a : Rate .height 1 f) :
    ∃ g, Rate .height 1 g ∧ ∀ {m n}, m ≤ n → f m ≤ g n := by
  obtain ⟨k,t⟩ := LocalCosts.single a
  exact ⟨fun h => 2^((logStar h+2)^k),(((Tier.height .height).add (.const 2)).pow k).exp 2,
    fun {m n} h => (t _).trans (power_le (Nat.pow_le_pow_left
      (Nat.add_le_add_right (height_mono h) 2) _))⟩

theorem levels_room : Room levels :=
  ((Room.var.power (.const 4)).add (.const 1)).mono
    (fun _ => Nat.succ_le_succ (Nat.log_le_self ..))

end
end Voronoi.RadiusBand
