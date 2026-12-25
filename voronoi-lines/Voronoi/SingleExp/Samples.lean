import Voronoi.StableRows.Triples
import Voronoi.Needle.Tested
import Voronoi.Tier.Final

/-!
# One bound for the samples at all smaller sizes
-/

namespace Voronoi.SingleExp

open Finset Exponent Exponent.Count Nearest Budget Arbitrary Towers Ledger Tier
open scoped Classical
noncomputable section

theorem cover {f : ℕ → ℕ} (a : Rate .height 1 f) :
    ∃ g, Rate .height 1 g ∧ ∀ {m n}, m ≤ n → f m ≤ g n := by
  obtain ⟨k,t⟩ := LocalCosts.single a
  exact ⟨_,(((height .height).add (.const 2)).pow k).exp 2,
    fun h => (t _).trans (power_le (Nat.pow_le_pow_left (Nat.add_le_add_right
      (height_mono h) 2) _))⟩

theorem tested :
    ∃ g, Tier.Rate .height 1 g ∧ ∀ n, Shadow.TripleCost n (g n) := by
  have room : Room levels := ((Room.var.power (.const 4)).add (.const 1)).mono
    (fun _ => Nat.succ_le_succ (Nat.log_le_self ..))
  obtain ⟨f,s,v⟩ := StableRows.triples Germ.limit
  obtain ⟨g,b,h⟩ := cover s
  exact ⟨_,(Rate.const 16).mul (b.input room),fun _ =>
    Needle.tested_of_price (f:=f) v (fun _ z => h z) le_rfl⟩

end
end Voronoi.SingleExp
