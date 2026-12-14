import Voronoi.Incidence.Totals

/-!
# Summing directed incidences of connected features
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}


namespace Cell

variable [Fintype α] [Nonempty α]
variable {A : Finset (Cell L × Cell L)}
variable (c : Allowance (Fintype.card α) d G) (lines : Distinct L)

omit [Fintype α] [Nonempty α] in
theorem one_target {P : Cell L → Prop} (has : ∀ a ∈ A, P a.1 ∧ x ∈ a.2.part)
    (bound : ∀ B : Finset (Cell L), (∀ C ∈ B, P C) → B.card ≤ n) : A.card ≤ n := by
  have inj : Set.InjOn Prod.fst (A : Set (Cell L × Cell L)) := by
    exact fun _ h _ k e => Prod.ext e (common (has _ h).2 (has _ k).2)
  rw [← card_image_of_injOn inj]
  refine bound _ ?_
  intro C h
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  exact (has a m).1

include c lines in
theorem at_samples {f : Cell L → R3} (point : ∀ D, f D ∈ D.part)
    (h : ∀ a ∈ A, f a.2 ∈ closure a.1.part) : A.card ≤ d^23 * transferCost (Fintype.card α) G := by
  have g : A.card ≤ ∑ D : Cell L, d^9*D.labels.card := by
    refine pay_by (P:=fun a D => a.2 = D) (fun a _ => ⟨_,mem_univ _,rfl⟩) ?_
    intro D _
    have e : mult L (f D) = D.labels.card := by rw [mult,winners_eq (D.exact_at (point D))]
    rw [← e]
    apply one_target (P:=fun C => f D ∈ closure C.part) (x:=f D) _
      (fun _ => approaching c lines)
    intro a ma
    simp only [mem_filter] at ma
    obtain ⟨m,rfl⟩ := ma
    exact ⟨h a m,point _⟩
  rw [← mul_sum] at g
  exact (g.trans (Nat.mul_le_mul_left _ (weight_total c lines))).trans_eq (by ring)

include c lines in
theorem at_special (h : ∀ a ∈ A, ∃ x ∈ a.2.part, a.1.Special x) :
    A.card ≤ d^13 * transferCost (Fintype.card α) G := by
  obtain ⟨W,e,p⟩ := listed c lines
  have g : A.card ≤ ∑ x ∈ W, d^11*weight L x := by
    refine pay_by (P:=fun a x => a.1.Special x ∧ x ∈ a.2.part) ?_ ?_
    · intro a m
      obtain ⟨x,b,q⟩ := h a m
      exact ⟨x,show x ∈ (W : Set R3) by rw [e]; exact q.listed,q,b⟩
    · intro x m
      have q : Listed L x := show x ∈ {x | Listed L x} by rw [← e]; exact m
      exact one_target (P:=fun C => C.Special x) (x:=x) (fun _ k => by
        simp only [mem_filter] at k
        exact k.2)
        (fun _ => special_count c lines q)
  rw [← mul_sum] at g
  exact (g.trans (Nat.mul_le_mul_left _ p)).trans_eq (by ring)

include c lines in
theorem touch_count (h : ∀ a ∈ A, a.1.Touch a.2) : A.card ≤ d^24 * transferCost (Fintype.card α) G := by
  choose f point u using sample_point lines
  have b := split_count (fun a m => u a.2 a.1 (h a m)) (fun _ _ => at_samples c lines point)
    (fun _ _ => at_special c lines)
  have e : d^23 + d^13 ≤ d^24 := by
    nlinarith only [Nat.pow_le_pow_right c.pos (by decide : 13 ≤ 23),
      Nat.mul_le_mul_right (d^23) (show 2 ≤ d from (by decide : 2 ≤ 100).trans c.base)]
  rw [← add_mul] at b
  exact b.trans (Nat.mul_le_mul_right _ e)

end Cell

end Voronoi.Arbitrary
