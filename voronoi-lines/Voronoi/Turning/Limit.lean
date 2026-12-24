import Voronoi.Turning.Compose

/-!
# Paying for a run of disjoint ranges
-/

namespace Voronoi.Turning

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
open Nearby Guard
variable {D : ℕ}

def length (V : Motion χ) (n : ℕ) := 2*(V.need+n)+1

theorem limit_length (pv : Current.Profile μ V) (a : Rate μ 0 x) (D k : ℕ) :
    Rate μ 1 (fun h => Anchors.amount (D*2+1) k (length (V h) (x h)+1)) :=
  Rates.amount (.const _) (.const _) ((Rates.rows pv.need a).add (.const 1))

theorem limit_cost (pv : Current.Profile μ V) (a : Rate μ 0 x) (t : Rate μ 2 (fun h => u h h)) :
    Rate μ 2 (fun h => Guard.cost (V h) (length (V h) (x h)) (u h) h) :=
  (((Rates.rows pv.need a).exp 2).rise.mul ((pv.cap _).add t)).density

end
end Voronoi.Turning
