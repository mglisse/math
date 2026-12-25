import Voronoi.AccountRows.Carry

/-!
# One exponential after adding the two account costs
-/

namespace Voronoi.AccountRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies Tier Accounts Sheets
open scoped Classical
noncomputable section

variable {d : ℕ}
variable {S : Sample R3 (some d)} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {q : ↥S.M → Node f} {o₁ o₂ : Bool} {K₀ D₀ D₁ n₀ J M : ℕ}
variable {c ε η R H G δ : ℝ} {B₀ : Stations.Data S.label}
variable {P₀ : Angles (some d)} {a₁ a₂ a₃ : ℕ → ℕ} {w₀ : ℕ → ℝ}

theorem small (x : Rate .height 1 a₁) (y : Rate .height 1 a₂) (z : Rate .height 1 a₃) :
    Rate .height 1 (fun h => price h a₁ a₂ a₃ + 1) :=
  ((((x.add y).mul (z.add (.const (2*Markers.fee)))).mul (.const 2)).add (.const 1)).add (.const 1)

end
end Voronoi.AccountRows
