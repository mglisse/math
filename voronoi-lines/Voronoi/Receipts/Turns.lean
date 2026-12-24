import Voronoi.Receipts.Price

/-!
# Length of the test after combining the two scales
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

theorem length (pv : Current.Profile μ V) (b : Rate μ 0 x) (D : ℕ) :
    Rate μ 1 (fun h => turns (V h) (x h) D) :=
  (Rates.amount (.const 0) (.const D) ((Launch.words pv b).add (.const 1))).add (.const 1)

end
end Voronoi.Receipts
