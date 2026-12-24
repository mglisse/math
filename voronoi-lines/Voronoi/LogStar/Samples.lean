import Voronoi.Threes.Cost
import Voronoi.Needle.Tested
import Voronoi.Receipts.Cover
import Voronoi.Tier.Final

/-!
# A common triple budget for all subfamilies
-/

namespace Voronoi.LogStar

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {r n j h k d : ℕ} {f g : ℕ → ℕ}
open Arbitrary Repetition Towers Tier

theorem levels_room : Room levels :=
  ((Room.var.power (.const 4)).add (.const 1)).mono
    (fun _ => Nat.succ_le_succ (Nat.log_le_self ..))

theorem tested :
    ∃ g, Tier.Rate .height 2 g ∧ ∀ n, Shadow.TripleCost n (g n) := by
  obtain ⟨f,s,v⟩ := Threes.triples (some Germ.limit)
  obtain ⟨g,b,h⟩ := Receipts.cover s
  exact ⟨_,(Rate.const 16).mul (b.input levels_room),fun _ =>
    Needle.tested_of_price (f:=f) v (fun _ z => h z) le_rfl⟩

end
end Voronoi.LogStar
