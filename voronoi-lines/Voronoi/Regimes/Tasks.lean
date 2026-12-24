import Voronoi.Regimes.Angular

/-!
# Summing the three counts
-/

namespace Voronoi.Regimes

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier
variable {C H L : ℕ}
open Charges

open Batch

theorem tasks (x : Covers p .low) (y : Covers p .middle) (z : Covers p .stable)
    (w : Guard.Bound (χ:=χ) (Soft.Eligible margin) (Tier.Rate .height 2)) : Enough p := by
  intro u a
  obtain ⟨_,r,f⟩ := x _ a
  obtain ⟨_,l,g⟩ := y _ a
  obtain ⟨_,t,h⟩ := z _ a
  obtain ⟨_,s,b⟩ := w
  exact ⟨_,((Rate.const 3).mul s).add (r.add (l.add t)),
    fun j => cut (division (f j) (g j) (h j)) (by norm_num [margin]) b⟩

end
end Voronoi.Regimes
