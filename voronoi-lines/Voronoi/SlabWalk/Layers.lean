import Voronoi.SlabWalk.Travel

/-!
# One step per edge and one more for strictness
-/

namespace Voronoi.SlabWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression ForwardFeet PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

/-- Travel comparisons on walks of length k suffice when the
chosen observation indices are more than k apart. -/
theorem layers (h : b*(k+1) ≤ n) : ∃ t : Fin b ↪o Fin n,
    ∀ ⦃i j⦄, i < j → (t i).val+k < (t j).val := by
  let f (i : Fin b) : Fin n :=
    ⟨i.val*(k+1), (Nat.mul_lt_mul_of_pos_right i.isLt (Nat.succ_pos _)).trans_le h⟩
  have sm : StrictMono f :=
    fun _ _ g => Nat.mul_lt_mul_of_pos_right (show _ < _ from g) (Nat.succ_pos _)
  refine ⟨OrderEmbedding.ofStrictMono f sm,?_⟩
  intro i j l
  have g := Nat.mul_le_mul_right (k+1) (show i.val+1 ≤ j.val from l)
  rw [Nat.succ_mul] at g
  exact g

def required (d m h : ℕ) := PlaneCopies.count d m h * (distance h+1)

theorem required_pos (d m h : ℕ) : 0 < required d m h :=
  Nat.mul_pos (count_pos _ _ _) (Nat.succ_pos _)

end
end Voronoi.SlabWalk
