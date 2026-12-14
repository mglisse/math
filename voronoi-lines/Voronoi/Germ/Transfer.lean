import Voronoi.Germ.Billing
import Voronoi.Arbitrary.Reduction

/-!
# From a bound on the records to a bound on all listed points
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

def Factor (K : ℕ) :=
  ∀ {α : Type} [Fintype α] {L : α → Site R3} {G : ℕ},
    1 ≤ Fintype.card α → 1 ≤ G → GenericCost (Fintype.card α) G → Distinct L →
    ∀ A : Finset R3, (∀ x ∈ A, Bad L x ∧ ¬ Fan.Core L x) →
      ∑ x ∈ A, mult L x ≤ K * (G * (Fintype.card α)^2)

variable [Fintype α] {K : ℕ} {A : Finset R3}

omit [Fintype α] in
def total (K : ℕ) := K + 2*(234*322) + 3

theorem bad (h : Factor K) (c : Allowance (Fintype.card α) d G)
    (n : 1 ≤ Fintype.card α) (r : ListCost (Fintype.card α) G)
    (l : Distinct L) (q : ∀ x ∈ A, Bad L x) :
    ∑ x ∈ A, mult L x ≤ (K+2*(234*322))*(G*(Fintype.card α)^2) := by
  let P := fun x => ¬ Fan.Core L x
  have a := h n c.one c.generic l (A.filter P)
    (fun x m => ⟨q x (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  have b := core_weight (A:=A.filter fun x => ¬ P x) r l
    (fun _ m => not_not.mp (mem_filter.mp m).2)
  rw [← sum_filter_add_sum_filter_not A P]
  exact (Nat.add_le_add a b).trans_eq (by ring)

theorem bill (h : Factor K) (c : Allowance (Fintype.card α) d G)
    (n : 1 ≤ Fintype.card α) (r : ListCost (Fintype.card α) G)
    (l : Distinct L) (q : ∀ x ∈ A, Listed L x) :
    ∑ x ∈ A, weight L x ≤ total K * (G*(Fintype.card α)^2) := by
  let X := A.filter (Bad L)
  let Y := A.filter fun x => ¬ Bad L x
  have a : ∑ x ∈ X, weight L x = ∑ x ∈ X, mult L x :=
    sum_congr rfl fun _ m => if_pos (mem_filter.mp m).2
  have b : ∑ x ∈ Y, weight L x = ∑ x ∈ Y, loadAt L x :=
    sum_congr rfl fun _ m => if_neg (mem_filter.mp m).2
  have u := a.le.trans (bad h c n r l (fun _ m => (mem_filter.mp m).2))
  have p := b.le.trans (mark_weight l (fun x m =>
    (q x (mem_filter.mp m).1).resolve_left (mem_filter.mp m).2))
  rw [← Finset.sum_filter_add_sum_filter_not A (Bad L)]
  exact (Nat.add_le_add u (p.trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ c.one)))).trans_eq (by unfold total; ring)

theorem cover (h : Factor K) (c : Allowance (Fintype.card α) d G)
    (n : 1 ≤ Fintype.card α) (r : ListCost (Fintype.card α) G) (l : Distinct L) :
    Payment L d G (total K * (G*(Fintype.card α)^2)) := by
  refine ⟨Nat.le_mul_of_pos_left _ (by unfold total; omega),
    list_by_mass (fun _ m => (show Listed L _ from m).positive) ?_⟩
  intro B sub
  exact (bill h c n r l (A:=B) (fun _ m => sub m)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos c.pos 2))

end
end Voronoi.Germ
