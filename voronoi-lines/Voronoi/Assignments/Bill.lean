import Voronoi.Assignments.Branch

/-!
# Total cost of the chord test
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

theorem bill (d : Chords.Parameters P c B A K R) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Rate μ (Current.extra μ+1) (fun h => d.cost (V h) h) := by
  have g := branch d.toTests pv pz
  exact ((pv.price _).density.add (g.add g)).mul ((Rate.const 2).mul (Current.letters (size d pv) _))

end
end Voronoi.Assignments
