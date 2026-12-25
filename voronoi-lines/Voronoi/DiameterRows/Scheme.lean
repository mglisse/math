import Voronoi.ResetCore.Field
import Voronoi.PoleRows.Marks

/-!
# Parameters for a constant number of normal observations on a diameter band
-/

namespace Voronoi.DiameterRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

/-- All parameters are fixed once the number of exceptional contacts is fixed. -/
structure Scheme (d : ℕ) where
  M : ℝ
  c : ℝ
  K : ℝ
  G : ℝ
  γ : ℝ
  ξ : ℝ
  R : ℝ
  b : ℕ
  high : PoleRows.Setup d M γ ξ R K b
  reset : ShortTurns.Setup M c K G γ
  enough : G ≤ K/4
  steps : ℕ
  unitCost : ℕ
  angular : ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
    {n L : ℕ} {D A : ℝ} {T : CoreTable.Table S Z n}, steps ≤ n → G ≤ A →
      AngularRows.Field T V E L A D c → ThinAt V E (unitCost*L)
  k : ℕ
  code : R3 → Fin k
  mesh : ∀ x y, ‖x‖ ≤ PoleRows.bound M → ‖y‖ ≤ PoleRows.bound M →
    code x = code y → ‖x-y‖ < ξ/4

abbrev Color (A : Scheme d) := Fin A.k × Fin A.k × Fin A.k
abbrev Tag (A : Scheme d) := Option (Bool × Color A)

def chosen (A : Scheme d) := A.steps + LocalLists.length A.b
def slots (A : Scheme d) := Fintype.card (Tag A) * (chosen A+1) + 1
def length (A : Scheme d) := 2 * slots A
def charge (A : Scheme d) (L : ℕ) := A.unitCost*L + (L+1)^2 * (16*2)
def cost (A : Scheme d) (L : ℕ) :=
  LocalTilt.price (slots A) (Fintype.card (Tag A)) (charge A L)

theorem pos (A : Scheme d) : 0 < length A := by unfold length slots; positivity

end
end Voronoi.DiameterRows
