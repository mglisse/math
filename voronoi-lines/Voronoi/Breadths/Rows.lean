import Voronoi.Breadths.Pin

/-!
# Rows for the spatial tests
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
open Breadth Bundle ContactOrder
open Ribbon (Edges Rows)
variable {ε τ : ℝ}

theorem steps (pv : Current.Profile μ V) (m : ℕ) :
    Rate μ 0 (fun h => Breadth.steps (V h) m) :=
  (pv.need.mul (.const (m+1))).add (.const 2)

theorem price (pv : Current.Profile μ V) (s : Rate μ 0 f) :
    Rate μ 2 (fun h => Breadth.price (V h) f h) :=
  (pv.cap _).add ((pv.need.mul s).rise.rise)

end
end Voronoi.Breadths
