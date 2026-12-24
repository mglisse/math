import Voronoi.Breadths.Schedule

/-!
# Controlling radii at the leaves of a spatial order
-/

namespace Voronoi.Breadths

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
open Ribbon
variable {D : ℕ}

theorem stacked (D m : ℕ) (pv : Current.Profile μ V) (s : Rate μ 0 x)
    (l : Rate μ 1 y) (a : Rate μ 2 f) (t : Rate μ 2 g) :
    Guard.Bound (χ:=χ) (Cover (fun S =>
      let h := levels S.n
      let n := 2*((V h).need+x h)+1
      Schedule S (Space.need D n*(y h+1)+1) (density (2^n*((V h).price (V h).need h+f h)) + g h)) m)
        (Rate μ 2) := by
  have n := Rates.rows pv.need s
  have fee := ((n.exp 2).rise.mul ((pv.cap (fun h => (V h).need)).add a)).density
  have l := ((Rates.space (.const D) n).mul (l.add (.const 1))).add (.const 1)
  exact count_cover m (schedule l (fee.add t))

end
end Voronoi.Breadths
