import Voronoi.Platforms.Angles

/-!
# Length of the test with local directions
-/

namespace Voronoi.Platforms

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Transverse
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Stations
variable {ε : ℝ} {D : ℕ}

theorem span (a : Tier.Rate .height 1 x) : Tier.Rate .height 1 (fun h => Stations.span (x h)) :=
  ((a.mul (.const 9)).add (.const 1)).mul (a.add (.const 1))

theorem count (a : Tier.Rate .height 1 x) : Tier.Rate .height 1 (fun h => Stations.count (x h)) :=
  (Rate.const _).mul a

theorem steps (pv : Current.Profile .height V) (a : Tier.Rate .height 1 x) :
    Tier.Rate .height 1 (fun h => Breadth.steps (V h) (needed (x h))) :=
  (pv.need.rise.mul ((count (span a)).add (.const 1))).add (.const 2)

theorem cases (a : Tier.Rate .height 1 x) :
    Tier.Rate .height 2 (fun h => Fintype.card (Case (x h))) := by
  simp only [Case,Word,Fintype.card_sum,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_bool]
  have k := (a.mul (.const 9)).add (.const 1)
  exact k.rise.add ((a.rise.mul (.const 2)).power k)

end
end Voronoi.Platforms
