import Voronoi.WalkSteps.Sample

/-!
# Spacing the steps before grouping by signs
-/

namespace Voronoi.WalkSteps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {c ε η J s : ℝ} {w : Finset S.label → ℝ}
variable {F G : S.label → S.label → Prop} {n m k l : ℕ}
variable {i j : Fin n} {U W E : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {d₀ : LocalSteps S c ε η J s w F n}

/-- The selected indices will still be widely enough spaced after
any further selection, even if it depends on the signs. -/
theorem Spaced.sub {t : Fin m → Fin n} (p : Spaced t l) (v : Fin k ↪o Fin m) :
    Spaced (t ∘ v) l := fun _ _ h => p (v.strictMono h)

def index (l : ℕ) (h : m*(l+1) ≤ n) (i : Fin m) : Fin n :=
  ⟨i.val*(l+1),(Nat.mul_lt_mul_of_pos_right i.isLt (Nat.succ_pos l)).trans_le h⟩

theorem spaced (l : ℕ) (h : m*(l+1) ≤ n) : Spaced (index l h) l := by
  intro i j d
  change i.val*(l+1)+l < j.val*(l+1)
  have f := Nat.mul_le_mul_right (l+1) (show i.val+1 ≤ j.val from d)
  rw [Nat.add_mul,one_mul] at f
  omega

theorem choose_times {U : Finset (Fin n)} (h : m ≤ U.card) :
    ∃ t : Fin m ↪o Fin n, ∀ i, t i ∈ U := by
  obtain ⟨W,sub,eq⟩ := le_card_iff_exists_subset_card.mp h
  exact ⟨W.orderEmbOfFin eq,fun i => sub (orderEmbOfFin_mem W eq i)⟩

end
end Voronoi.WalkSteps
