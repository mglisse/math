import Voronoi.EscapeRows.Moves

/-!
# Paying once per window and once for all moving pairs
-/

namespace Voronoi.EscapeRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

theorem cover (P : Z → Fin m → Prop)
    (fixed : ∀ F ⊆ E, ∀ i, (∀ e ∈ F, P e i) → ThinAt V F J)
    (other : ∀ F ⊆ E, (∀ i, ∀ e ∈ F, ¬P e i) → ThinAt V F J') :
    ThinAt V E ((m+1)*(J+J')) := by
  let Q : Option (Fin m) → Z → Prop
    | none => fun e => ∀ i, ¬P e i
    | some i => fun e => P e i
  let U (i) := E.filter (Q i)
  have sub (i) : U i ⊆ E := filter_subset _ _
  have mem (i e) : e ∈ U i ↔ e ∈ E ∧ Q i e := mem_filter
  have size : (univ : Finset (Option (Fin m))).card = m+1 := by simp
  rw [← size]
  refine Log.Cut.Overlap.Thin.cover U (fun _ _ => filter_subset _ _) ?_ ?_
  · intro e l
    by_cases h : ∃ i, P e i
    · obtain ⟨i,u⟩ := h
      exact ⟨some i,mem_univ _,(mem (some i) e).mpr ⟨l,u⟩⟩
    exact ⟨none,mem_univ _,(mem none e).mpr ⟨l,not_exists.mp h⟩⟩
  intro i _
  cases i with
  | none =>
    exact Log.Cut.Overlap.Thin.mono (other _ (sub none)
      (fun i _ t => ((mem none _).mp t).2 i)) (Nat.le_add_left _ _)
  | some i =>
    exact Log.Cut.Overlap.Thin.mono (fixed _ (sub (some i)) i
      (fun _ t => ((mem (some i) _).mp t).2)) (Nat.le_add_right _ _)

end
end Voronoi.EscapeRows
