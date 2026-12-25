import Voronoi.CourseCount.Spread
import Voronoi.Bundle.Sum

/-!
# A bounded number of parts per pair suffices
-/

namespace Voronoi.CourseCount

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

open Budget

variable {χ : Option ℕ}

theorem parts {Q W : Sample R3 χ → Prop} (a : Guard.Bound (χ:=χ) W (Rate .height 1)) (b : ℕ)
    (plan : ∀ (S : Sample R3 χ), Q S → ∃ (β : Type) (z : Finset S.label → β),
      (∀ e ∈ Count.support S.M, ((occurrences S.M e).image z).card ≤ b) ∧
      ∀ i ∈ S.M, W (S.piece z i)) : Guard.Bound (χ:=χ) Q (Rate .height 1) := by
  obtain ⟨f,s,h⟩ := a
  refine ⟨_,(Rate.const b).mul s,?_⟩
  intro S p
  obtain ⟨β,z,sz,good⟩ := plan S p
  let A (t : β) := S.M.filter fun j => z j = t
  have c : S.M.card = ∑ t ∈ S.M.image z, (A t).card :=
    card_eq_sum_card_fiberwise (f:=z) (fun _ m => mem_image_of_mem z m)
  have pay (t) (l : t ∈ S.M.image z) :
      (A t).card ≤ (Count.support (A t)).card * f (levels S.n) := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    exact h _ (good i m)
  have l := sum_le_sum pay
  rw [← sum_mul] at l
  have u := sum_le_sum sz
  rw [← Bundle.sum_support,sum_const,smul_eq_mul] at u
  exact c.le.trans (l.trans ((Nat.mul_le_mul_right _ u).trans_eq (by ring)))

end
end Voronoi.CourseCount
