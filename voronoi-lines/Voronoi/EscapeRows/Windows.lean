import Voronoi.AnchorRows.Test

/-!
# Dividing the observations into consecutive windows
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

def Windows (s : Fin m → (Fin b ↪o Fin n)) :=
  ∀ ⦃i j⦄, i < j → ∀ u v, s i u < s j v

theorem windows (a : m*b ≤ n) : ∃ s : Fin m → (Fin b ↪o Fin n), Windows s := by
  have within (i : Fin m) (u : Fin b) : i.val*b + u.val < (i.val+1)*b := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left u.isLt _
  let f (i : Fin m) (u : Fin b) : Fin n :=
    ⟨i.val*b+u.val,(within i u).trans_le ((Nat.mul_le_mul_right _ i.isLt).trans a)⟩
  have sm (i : Fin m) : StrictMono (f i) := fun _ _ h => Nat.add_lt_add_left h _
  refine ⟨fun i => OrderEmbedding.ofStrictMono _ (sm i),?_⟩
  intro i j lt u v
  exact (within i u).trans_le ((Nat.mul_le_mul_right b (show i.val+1 ≤ j.val from lt)).trans
    (Nat.le_add_right _ v.val))

end
end Voronoi.EscapeRows
