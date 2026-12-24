import Voronoi.Mount.Distance

/-!
# Uniqueness on a pair and comparability of distances at its two ends
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [MetricSpace E] {u v : Time S}

namespace Base
variable (p : Base S E)

theorem unique : PairUnique p.place (pairs S) := by
  intro e i j a b t g
  have h : dist (p.place (side t e) i) (p.place (side t e) j) = 0 := by rw [g,dist_self]
  exact p.plan.inj p.wide a b t (dist_eq_zero.mp ((p.short (h.trans_lt p.wide.1)).symm.trans h))

theorem comparable : Comparable p.place (pairs S) 3 := by
  intro x y u v a b
  by_cases eq : p.plan.idx u = p.plan.idx v
  · rw [p.localize _ eq,p.localize _ eq]
    exact p.plan.comp p.wide _ _ _ _ a b
  rw [p.outside _ eq,p.outside _ eq]
  exact le_mul_of_one_le_left dist_nonneg (by norm_num)

end Base

end
end Voronoi.Mount
