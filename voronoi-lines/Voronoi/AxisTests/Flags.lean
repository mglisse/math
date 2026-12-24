import Voronoi.Trials.Count

/-!
# Counting nested flag tests
-/

namespace Voronoi.AxisTests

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
open Trials
variable {τ : ℝ}

def fee (P : Angles χ) (V : Motion χ) (m l : ℕ) :=
  m^V.need * V.price V.need l + V.need * P.labels l

theorem flag_length (a : Current.Profile μ V) (m : ℕ) :
    Rate μ 0 (fun h => 2 * Flags.count (V h).need m) :=
  (Rate.const 2).mul ((a.need.mul (.const (m+1))).add (.const 1))

theorem fee_bound (a : Current.Profile μ V) (z : Rate μ 0 P.labels) (m : ℕ) :
    Rate μ 2 (fun h => fee P (V h) m h) :=
  ((a.need.exp m).rise.mul (a.cap _)).add (a.need.rise.rise.mul z.rise.rise)

end
end Voronoi.AxisTests
