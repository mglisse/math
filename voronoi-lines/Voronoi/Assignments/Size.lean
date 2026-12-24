import Voronoi.Assignments.Rows

/-!
# Total number of observations used in the chord test
-/

namespace Voronoi.Assignments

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
open Copies Bundle Chords
variable {τ κ : ℝ} {β : Type}

theorem size (d : Chords.Parameters P c B A K R) (pv : Current.Profile μ V) :
    Rate μ 0 (fun h => d.size (V h)) :=
  ((Rate.const _).mul (pv.need.add (((Rate.const 2).mul (rows d.toTests pv)).add (.const 1)))).add
    (.const 1)

end
end Voronoi.Assignments
