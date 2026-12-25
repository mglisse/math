import Voronoi.SlowTurns.Stages

/-!
# Parameters for combining the two angular regimes
-/

namespace Voronoi.NormalRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

/-- The gap and cap are independent of the number of copies.
One plan for a fixed exposure handles every contact box. -/
structure Scheme (d : ℕ) (M c K : ℝ) where
  sizes : Sizes M c K
  travel : OpposedRows.Plan d
  steps : ℕ
  unitCost : ℕ
  angular : ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
    {n L : ℕ} {D : ℝ} {T : CoreTable.Table S Z n}, steps ≤ n →
      AngularRows.Field T V E L (K/4) D c → ThinAt V E (unitCost*L)

abbrev Tag := Option (Bool → Bool)

def chosen (A : Scheme d M c K) (h : ℕ) := A.travel.length h + A.steps

def slots (A : Scheme d M c K) (h : ℕ) := Fintype.card Tag * chosen A h + 1

def length (A : Scheme d M c K) (h : ℕ) := 2 * slots A h

def cost (A : Scheme d M c K) (L h : ℕ) :=
  LocalTilt.price (slots A h) (Fintype.card Tag) (A.travel.cost L h + A.unitCost*L)

end
end Voronoi.NormalRows
