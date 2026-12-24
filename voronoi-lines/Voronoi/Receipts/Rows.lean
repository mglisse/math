import Voronoi.Receipts.Branches

/-!
# Price of the long test in the two-scale argument
-/

namespace Voronoi.Receipts

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open TwoScales

theorem rows (pv : Current.Profile μ V) (b : Rate μ 0 x) :
    Rate μ 0 (fun h => Soft.rows (V h) (x h)) :=
  (pv.need.mul ((b.add (.const 1)).add (.const 1))).add (.const 1)

theorem long (pv : Current.Profile μ V) (a : Rate μ (Current.extra μ+1) (fun h => u h h)) :
    Rate μ (Current.extra μ+1) (fun h => Soft.price (V h) (u h) h) :=
  (pv.price _).density.add (a.mul ((Rate.const 2).mul (pv.need.lift (Nat.zero_le _))))

end
end Voronoi.Receipts
