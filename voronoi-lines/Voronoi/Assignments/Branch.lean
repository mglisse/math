import Voronoi.Assignments.Size

/-!
# The ordinary and fast alternatives on one branch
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

theorem regular (d : Chords.Regular P c B K R) (pz : Rate μ 0 P.labels) : Rate μ 0 d.cost := by
  have p := pz.density.mul (.const (2*(d.endsN*2)))
  exact (p.mul (.const _)).add ((p.mul (.const _)).mul (.const _))

theorem branch (d : Chords.Tests P c B K R) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Rate μ (Current.extra μ+1) (fun h => d.branch (V h) h) :=
  (((regular d.toRegular pz).lift (Nat.zero_le _)).add (fee pv pz).density).mul (grid d pv)

end
end Voronoi.Assignments
