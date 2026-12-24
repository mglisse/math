import Voronoi.Assignments.Fast

/-!
# Number and cost of radial sectors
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

theorem rows (d : Chords.Tests P c B K R) (pv : Current.Profile μ V) :
    Rate μ 0 (fun h => d.rows (V h)) :=
  ((Rate.const _).mul ((Rate.const 10).mul (fast pv P))).add (.const 1)

theorem grid (d : Chords.Tests P c B K R) (pv : Current.Profile μ V) :
    Rate μ (Current.extra μ+1) (fun h => d.grid.cost (trials (V h) P)) :=
  (Rate.const 2).mul (Current.letters (rows d pv) _)

end
end Voronoi.Assignments
