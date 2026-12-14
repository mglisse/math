import Voronoi.Arbitrary.Chance

/-!
# Double counting by sampled objects
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

namespace Draw

variable {β : Type} {A : Finset β} {F : β → Finset α}
variable {q k cap : ℕ} {P : β → (α → Color b) → Prop}

noncomputable def hits (A : Finset β) (P : β → (α → Color b) → Prop) (f : α → Color b) :=
  A.filter fun x => P x f

theorem mem_hits {f : α → Color b} {x : β} : x ∈ hits A P f ↔ x ∈ A ∧ P x f := mem_filter

theorem hits_sub (A : Finset β) (P : β → (α → Color b) → Prop) (f : α → Color b) :
    hits A P f ⊆ A := filter_subset _ _

structure Trials (A : Finset β) (F : β → Finset α) (q : ℕ)
    (P : β → (α → Color b) → Prop) : Prop where
  pos : 0 < b
  extra : q ≤ 1
  size : ∀ i ∈ A, b ≤ (F i).card ∧ (F i).card < 2*b
  test : ∀ i ∈ A, Test (F i) q (P i)

variable [Fintype α]

theorem Trials.count {cost : (α → Color b) → ℕ} (h : Trials A F q P)
    (upper : ∀ f, (hits A P f).card ≤ m * cost f)
    (moment : (∑ f ∈ all α b, cost f) * (width b)^k ≤ cap * (all α b).card) :
    A.card * b^k ≤ cap * m * factor * b^q := by
  let C := all α b
  have one (i) (hi : i ∈ A) := (h.test i hi).chance h.extra h.pos
    (h.size i hi).1 (h.size i hi).2
  have lower := Finset.sum_le_sum one
  rw [sum_const,smul_eq_mul,← sum_mul,← sum_mul,transpose] at lower
  have high : (∑ f ∈ C, (hits A P f).card) ≤ m * ∑ f ∈ C, cost f :=
    (Finset.sum_le_sum (s:=C) (fun f _ => upper f)).trans_eq (Finset.mul_sum _ _ _).symm
  have w : b^k ≤ (width b)^k := Nat.pow_le_pow_left (by unfold width; omega) _
  apply Nat.le_of_mul_le_mul_right _ (all_pos α b)
  calc
    _ = A.card*C.card*b^k := by unfold C; ring
    _ ≤ ((∑ f ∈ C, (hits A P f).card)*factor*b^q) * (width b)^k :=
      Nat.mul_le_mul lower w
    _ ≤ (m*(∑ f ∈ C, cost f)*factor*b^q) * (width b)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ high))
    _ = ((∑ f ∈ C, cost f)*(width b)^k) * (m*factor*b^q) := by ring
    _ ≤ cap*C.card*(m*factor*b^q) := Nat.mul_le_mul_right _ moment
    _ = _ := by unfold C; ring

theorem Trials.linear (h : Trials A F 0 P) (V : Finset α)
    (upper : ∀ f, (hits A P f).card ≤ m * (kept V f).card) :
    A.card * b ≤ 7 * factor * m * V.card := by
  have e : (∑ f ∈ all α b, (kept V f).card) * (width b)^1 ≤
      (7*V.card) * (all α b).card := by
    rw [pow_one]
    exact (first V b).trans_eq (by ring)
  simpa only [pow_one] using (h.count (cost:=fun f => (kept V f).card) upper e).trans_eq
    (by ring : _ = 7 * factor * m * V.card)

theorem Trials.quadratic (h : Trials A F q P) {V : Finset α} (small : b ≤ V.card)
    (upper : ∀ f, (hits A P f).card ≤ m * (kept V f).card^2) :
    A.card * b^2 ≤ 322 * factor * m * V.card^2 * b^q := by
  exact (h.count (cost:=fun f => (kept V f).card^2) upper
    (second V small h.pos)).trans_eq (by ring)

theorem Trials.triples (h : Trials A F 0 P) {V : Finset α} (small : b ≤ V.card)
    (upper : ∀ f, (hits A P f).card ≤ m * b^2 * (kept V f).card^2) :
    A.card ≤ 322 * factor * m * V.card^2 := by
  exact Nat.le_of_mul_le_mul_right ((h.quadratic small upper).trans_eq (by ring))
    (pow_pos h.pos 2)

theorem Trials.quartets (h : Trials A F 1 P) {V : Finset α} (small : b ≤ V.card)
    (upper : ∀ f, (hits A P f).card ≤ m * (kept V f).card^2) :
    A.card*b ≤ 322 * factor * m * V.card^2 := by
  apply Nat.le_of_mul_le_mul_right _ h.pos
  rw [mul_assoc,← sq]
  exact (h.quadratic small upper).trans_eq (by ring)

end Draw

end Voronoi.Arbitrary
