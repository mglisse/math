import Voronoi.Arbitrary.Local

/-!
# From the generic estimate and the sphere bound to all features
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] [Nonempty α] {A : Finset (Cell L)}

theorem charged_count (c : Allowance (Fintype.card α) d G) (dist : Distinct L)
    (f : ∀ C ∈ A, ∃ x, C.Charged x) :
    A.card ≤ d^12 * transferCost (Fintype.card α) G := by
  obtain ⟨W,e,p⟩ := listed c dist
  have g : A.card ≤ ∑ x ∈ W, d^10 * weight L x := by
    refine pay_by (P:=Cell.Charged) ?_ ?_
    · intro C m
      obtain ⟨x,b⟩ := f C m
      exact ⟨x,show x ∈ (W : Set R3) by rw [e]; exact b.listed,b⟩
    · intro x m
      exact local_bound L c dist x (show x ∈ {x | Listed L x} by rw [← e]; exact m) _ fun _ b => (mem_filter.mp b).2
  rw [← mul_sum] at g
  exact (g.trans (Nat.mul_le_mul_left _ p)).trans_eq (by ring)

theorem reduce (c : Allowance (Fintype.card α) d G) (dist : Distinct L) :
    Fintype.card (Cell L) ≤ d^13 * transferCost (Fintype.card α) G := by
  let n := Fintype.card α
  let W := transferCost n G
  have g : (Finset.univ : Finset (Cell L)).card ≤ W + (d*W + (d^12*W + d^12*W)) := by
    refine split_count (fun C _ => C.classification)
      (fun _ _ h => (Cell.singletons dist h).trans c.square) ?_
    intro A _ plan
    refine split_count plan
      (fun _ _ h => (Cell.uncut_pairs c.tags h).trans (Nat.mul_le_mul_left d c.square)) ?_
    intro B _ wins
    refine split_count wins ?_ (fun _ _ => charged_count c dist)
    intro Y _ good
    exact (Cell.kept_count c (Cell.pay_top c dist (A:=Y)) good).trans
      (Nat.mul_le_mul_left _ (cost_le n G))
  rw [card_univ] at g
  have a : 1 + (d + (d^12 + d^12)) ≤ d^13 := by
    have p : 1 ≤ d^12 := one_le_pow₀ c.pos
    have q : d ≤ d^12 := by simpa using Nat.pow_le_pow_right c.pos (by decide : 1 ≤ 12)
    nlinarith only [p,q,Nat.mul_le_mul_right (d^12) c.base]
  exact g.trans ((le_of_eq (by ring : W + (d*W + (d^12*W + d^12*W)) =
    (1 + (d + (d^12 + d^12)))*W)).trans (Nat.mul_le_mul_right _ a))

end Voronoi.Arbitrary
