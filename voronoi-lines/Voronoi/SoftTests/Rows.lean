import Voronoi.Breadths.Count
import Voronoi.Receipts.Turns
import Voronoi.Soft.Count

/-!
# Number of rows in the long test
-/

namespace Voronoi.SoftTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Copies ShortPairs Soft
variable {r κ : ℝ}

def length (d : Chords.Parameters P c B A J r) (V : Motion χ) :=
  5 + Soft.rows V (d.size V)

theorem rows (pv : Current.Profile μ V) (d : Chords.Parameters P c B A J r) :
    Rate μ 0 (fun h => length d (V h)) :=
  (Rate.const 5).add (Receipts.rows pv (Assignments.size d pv))

end
end Voronoi.SoftTests
