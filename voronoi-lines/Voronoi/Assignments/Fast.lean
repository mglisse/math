import Voronoi.Assignments.Reduce

/-!
# The moving-pair and angle alternatives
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

theorem fast (pv : Current.Profile μ V) (P : Angles χ) :
    Rate μ 0 (fun h => fastRows (V h) P) :=
  ((Rate.const 2).mul ((pv.need.add (.const (P.atQ 0).b)).add (.const 2))).add (.const 1)

theorem fee (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Rate μ (Current.extra μ+1) (fun h => fastFee (V h) P h) :=
  (Current.letters (fast pv P) 2).mul ((pv.price _).add (pz.lift (Nat.zero_le _)))

end
end Voronoi.Assignments
