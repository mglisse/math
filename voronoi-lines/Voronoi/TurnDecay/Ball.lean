import Voronoi.Exponent.GeometricTests
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Two nearby terms in a short list
-/

namespace Voronoi.TurnDecay

open Finset Exponent
open scoped Classical
noncomputable section

variable {n m b L : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {i j k l : Fin n} {a : Bool} {K G M A B R ε δ : ℝ}
variable {P : Fin n → Z → R3} {w : Fin n → Z → ℝ} {t : Fin b ↪o Fin n}

/-- The length depends only on the ratio between the radius
of the ball and the allowed error. -/
def ListBound (K ε : ℝ) (b : ℕ) :=
  ∀ (P : Fin b → R3) {o : R3} {r : ℝ}, 0 < r →
    (∀ i, ‖P i-o‖ ≤ K*r) → ∃ i j, i < j ∧ ‖P i-P j‖ < ε*r

theorem ball (K : ℝ) (p : 0 < ε) : ∃ b, 0 < b ∧ ListBound K ε b := by
  obtain ⟨m,c,h⟩ := mesh R3 K p
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  intro P o r pos cap
  let f (i) := r⁻¹ • (P i-o)
  have size (i) : ‖f i‖ ≤ K := by
    rw [show f i = r⁻¹ • (P i-o) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,
      ← div_eq_inv_mul,div_le_iff₀ pos]
    exact cap i
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (c ∘ f)
    (by rw [Fintype.card_fin,Fintype.card_fin]; omega)
  have z := h _ _ (size i) (size j) e
  unfold f at z
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,
    ← div_eq_inv_mul,div_lt_iff₀ pos] at z
  rcases ne.lt_or_gt with l|l
  · exact ⟨i,j,l,z⟩
  exact ⟨j,i,l,(norm_sub_rev _ _).trans_lt z⟩

end
end Voronoi.TurnDecay
