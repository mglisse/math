import Voronoi.Receipts.Rows

/-!
# Summing the two tests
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

theorem total (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels)
    (d : Chords.Parameters P c B A J R) (b : Rate μ 0 x) :
    Rate μ (Current.extra μ+1) (fun h => priceAt (V h) (x h) (Soft.price (V h) (d.cost (V h))) h) := by
  have t := long pv (u:=fun h => d.cost (V h)) (Assignments.bill d pv pz)
  have f := Launch.both pv b (u:=fun h => Soft.price (V h) (d.cost (V h))) t
  exact f.add f

end
end Voronoi.Receipts
