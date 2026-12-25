import Voronoi.NormalRows.Select

/-!
# A polynomial number of rows at single exponential cost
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

variable (A₀ : Scheme d M c K)

theorem pos (h : ℕ) : 0 < length A₀ h := by unfold length slots; positivity

theorem poly_slots : Rate .height 0 (slots A₀) :=
  ((Rate.const _).mul (A₀.travel.poly.add (.const A₀.steps))).add (.const 1)

theorem poly : Rate .height 0 (length A₀) := (Rate.const 2).mul (poly_slots A₀)

theorem single (L : ℕ) : Rate .height 1 (cost A₀ L) :=
  (((poly_slots A₀).exp 2).mul (.const _)).mul ((A₀.travel.single L).add (.const _))

end
end Voronoi.NormalRows
