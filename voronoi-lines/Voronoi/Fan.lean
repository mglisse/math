import Voronoi.Fan.Count
import Voronoi.Levels.Special

/-!
# Transferring the total multiplicity away from large continuing groups
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

/-- For noncontinuing ties the full multiplicity transfers at the generic
cost, except when almost all the winners continue along a common curve.
The bound holds over all multiplicity classes at once. -/
theorem local_reduction : ∃ K : ℕ, ∀ {α : Type} [Fintype α] {L : α → Site R3} {G : ℕ},
    1 ≤ Fintype.card α → 1 ≤ G → NearCost L G → Distinct L →
    ∀ A : Finset R3, (∀ x ∈ A, Bad L x ∧ ¬ Core L x) →
      ∑ x ∈ A, mult L x ≤ K * (G * (Fintype.card α)^2) := by
  obtain ⟨d,_,allow⟩ := fixed_allowance
  obtain ⟨k,pack⟩ := capacity
  refine ⟨1024*(2*d) + 896 + (k+256)*3,?_⟩
  intro α _ L G n one c lines A h
  have b := Finset.sum_le_sum (s:=A) fun x m => pack.local_bound (h x m).1 (h x m).2
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_filter] at b
  have m := Levels.bad_count (allow one c) (L:=L) (W:=A) (fun _ a => (h _ a).1)
  have f := all_endpoints n c A
  have l := mark_weight (A:=A.filter (Mark L)) lines (fun _ a => (mem_filter.mp a).2)
  have q := l.trans (Nat.mul_le_mul_left 3
    (Nat.le_mul_of_pos_left ((Fintype.card α)^2) one))
  exact b.trans ((Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ m) f)
    (Nat.mul_le_mul_left _ q)).trans_eq (by ring))

theorem reduction : ∃ K : ℕ, ∀ {α : Type} [Fintype α] {L : α → Site R3} {G : ℕ},
    1 ≤ Fintype.card α → 1 ≤ G → GenericCost (Fintype.card α) G → Distinct L →
    ∀ A : Finset R3, (∀ x ∈ A, Bad L x ∧ ¬ Core L x) →
      ∑ x ∈ A, mult L x ≤ K * (G * (Fintype.card α)^2) := by
  obtain ⟨K,h⟩ := local_reduction
  exact ⟨K,fun {_} [_] {L} {_} n one c => h n one (c.near L)⟩

end
end Voronoi.Fan
