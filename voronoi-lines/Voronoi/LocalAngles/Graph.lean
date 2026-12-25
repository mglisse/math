import Voronoi.LocalAngles.Result
import Voronoi.Orders.Density

/-!
# The local angular bound for arbitrary edge subsets and arbitrary weights
-/

namespace Voronoi.LocalAngles

open Finset Exponent Exponent.Count Nearest Synchrony Exposure Sectors WalkSteps Log.Cut.Overlap ColumnChoices Towers
open scoped Classical
noncomputable section

variable {c ε η J s : ℝ} {d k l m n q r : ℕ} {S : Sample R3 (some d)}
variable {G : S.label → S.label → Prop} {w : Finset S.label → ℝ} {Y : Layout S}
variable {X : LocalSteps S c ε η J s w G n} {L : S.label → Site R3}
variable {E W F B : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r' b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

theorem weighted :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ χ, ∃ A : ℕ, 0 < A ∧
      ∀ (S : Sample R3 χ) ⦃ε η J s : ℝ⦄ ⦃w : Finset S.label → ℝ⦄
        ⦃G : S.label → S.label → Prop⦄ ⦃n : ℕ⦄ ⦃E : Finset (S.label × S.label)⦄,
      LocalSteps S c ε η J s w G n → A*(logStar S.n+3) ≤ n →
      (∀ e ∈ E, G e.1 e.2) →
      Timeline.Cheap E (A*2^((logStar S.n+3)*916)) := by
  obtain ⟨c₀,pc₀,h⟩ := local_angles
  refine ⟨c₀,pc₀,?_⟩
  intro c pc cap χ
  obtain ⟨k,pk,a⟩ := h c pc cap χ
  let A := Orders.density k
  have le : k ≤ A := by unfold A Orders.density; omega
  refine ⟨A,pk.trans_le le,?_⟩
  intro S ε η J s w G n E X size sub
  have d := a.cover X ((Nat.mul_le_mul_right _ le).trans size) (Budget.levels S.n)
  have e := Orders.cheap d S.rank_size sub
  have eq (m : ℕ) : Orders.density (k*m) = A*m := by unfold A Orders.density; ring
  rw [← eq]
  exact e

theorem graph :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ χ, ∃ A : ℕ, 0 < A ∧
      ∀ (S : Sample R3 χ) ⦃ε η J s : ℝ⦄ ⦃w : Finset S.label → ℝ⦄
        ⦃G : S.label → S.label → Prop⦄ ⦃n : ℕ⦄ ⦃E : Finset (S.label × S.label)⦄,
      LocalSteps S c ε η J s w G n → A*(logStar S.n+3) ≤ n →
      (∀ e ∈ E, G e.1 e.2) →
      E.card ≤ A*2^((logStar S.n+3)*916)*S.n := by
  obtain ⟨c₀,pc₀,h⟩ := weighted
  refine ⟨c₀,pc₀,?_⟩
  intro c pc cap χ
  obtain ⟨k,pk,a⟩ := h c pc cap χ
  refine ⟨k,pk,?_⟩
  intro S ε η J s w G n E X size sub
  simpa [Sample.n] using a S X size sub (fun _ => 1)

end
end Voronoi.LocalAngles
