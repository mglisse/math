import Voronoi.LocalGrid.Moving

/-!
# Repeating observations with bounded multiplicity inside a gap
-/

namespace Voronoi.LocalGrid

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork
open scoped Classical
noncomputable section


variable {α β ν : Type} {h b k n C D i j t r : ℕ}
variable {S T U V : Finset ν} {P Q : Finset ℕ}
variable {events : α → Finset ℕ} {f : ν → α × α} {d : ν → ℕ} {w : ν → β}
variable {e : α × α} {u v : ν}

variable [DecidableEq α]

def price (b j : ℕ) := LocalWindows.multiplier (b-1) (Towers.logStar (4*2^j))

theorem count_image [Fintype α] [DecidableEq β] (p : fewInGap S f d events w n)
    (pos : 2 ≤ b) (size : P.card ≤ 2^h) (inside : Valid events P)
    (bound : LocalWindows.Test id (appear S f d) (S.image f) b D) :
    (S.image w).card ≤ (price b h * (S.image f).card +
      price b h * D * weight events) * (n+n) := by
  obtain ⟨V,l,a,c⟩ := thin p
  have s := image_mono f l
  have test : LocalWindows.Test id (appear V f d) (V.image f) (b-1+1) D := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
    intro Z β _ e y x m t
    exact bound Z β e y x (fun z => s (m z)) (fun i z =>
      image_mono d (filter_subset_filter _ l) (t i z))
  have vc (x) := (card_le_card (inside x)).trans size
  have z := LocalWindows.estimate (by omega : 0 < b-1) vc
    (show LocalWindows.Paid id (appear V f d) events (V.image f) from a.both) test
  change mass _ _ ≤ price b h * _ at z
  rw [a.cost,mul_add,← mul_assoc] at z
  exact c.trans (Nat.mul_le_mul_right _ (z.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (card_le_card s)) _)))

end
end Voronoi.LocalGrid
