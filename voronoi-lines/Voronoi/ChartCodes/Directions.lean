import Voronoi.WalkBands.Continue
import Voronoi.LocalTilt.Colors

/-!
# Finite direction codes even for zero arguments
-/

namespace Voronoi.ChartCodes

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies WalkBands Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}
variable {M₀ : ℝ} {D g C : ℕ} {u : R3 → Fin g}

theorem dir_le (x : R3) : ‖Frame.direction x‖ ≤ 1 := by
  by_cases z : x = 0
  · simp [z,Frame.direction]
  exact (Frame.dir_unit (norm_pos_iff.mpr z)).le

def Fine (u : R3 → Fin g) (δ : ℝ) :=
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → u x = u y → ‖x-y‖ < δ

def Aligned (T : Table S Z n) (E : Finset Z) (B : Scale R3) (u : R3 → Fin g)
    (t : Fin b ↪o Fin n) (a : Fin g) :=
  ∀ e ∈ E, ∀ i, u (ListCopies.dir T B e (t i)) = a

theorem along (p : Fine u δ) {a : Fin g} (h : Aligned T E B u t a) :
    WalkBands.Along (T.pick t) E B δ := by
  intro x m y r i j
  exact (p _ _ (dir_le _) (dir_le _) ((h _ m i).trans (h _ r j).symm)).le

end
end Voronoi.ChartCodes
