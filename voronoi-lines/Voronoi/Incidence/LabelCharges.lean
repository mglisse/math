import Voronoi.Incidence.Fixed

/-!
# Summing the sizes of exact nearest sets at paid components
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}


/-- One entry for each incidence of a label with a feature. -/
abbrev Entry (L : α → Site R3) := Σ _ : Cell L, α

namespace Entry

variable {A : Finset (Entry L)} {C : Cell L} {K : Finset α}

theorem one_feature (g : ∀ a ∈ A, a.fst = C ∧ a.snd ∈ K) : A.card ≤ K.card := by
  apply Finset.card_le_card_of_injOn (fun a : Entry L => a.snd) (fun _ m => (g _ m).2)
  exact fun _ h _ k e => Sigma.ext ((g _ h).1.trans (g _ k).1.symm) (heq_of_eq e)

theorem one_point (g : ∀ a ∈ A, x ∈ a.fst.part ∧ a.snd ∈ K) : A.card ≤ K.card := by
  apply Finset.card_le_card_of_injOn (fun a : Entry L => a.snd) (fun _ m => (g _ m).2)
  exact fun _ h _ k e => Sigma.ext (Cell.common (g _ h).1 (g _ k).1) (heq_of_eq e)

variable [Fintype α] [Nonempty α]
variable (c : Allowance (Fintype.card α) d G) (lines : Distinct L)

include c lines in
theorem over_link (q : Listed L x)
    (g : ∀ a ∈ A, a.snd ∈ a.fst.labels ∧ 3 ≤ a.fst.labels.card ∧
      a.fst.Charged x ∧ x ∉ a.fst.part) : A.card ≤ d^6*(5*weight L x) := by
  obtain ⟨t,Z,link⟩ := links c lines x
  have p : ∀ C ∈ A.image Sigma.fst, Cell.Charged C x ∧ x ∉ C.part := by
    intro C m
    obtain ⟨a,h,rfl⟩ := mem_image.mp m
    exact (g a h).2.2
  obtain ⟨K,h,v⟩ := link.scope q p
  obtain ⟨Y,e,u⟩ := link.high_list c K
  refine le_trans (pay_by (P:=fun a y => y ∈ a.fst.part) ?_ ?_)
    (u.trans (Nat.mul_le_mul_left _ h))
  · intro a m
    have r := v a.fst (mem_image_of_mem Sigma.fst m)
    obtain ⟨y,b,s⟩ := r.meets
    refine ⟨_,(in_high_list e).mpr (r.high (subset_closure b) s ?_),b⟩
    rw [mult,winners_eq (a.fst.exact_at b)]
    exact (g a m).2.1
  · intro y _
    apply one_point (x:=y) (K:=group L K y)
    intro a m
    obtain ⟨b,w⟩ := mem_filter.mp m
    exact ⟨w,(v _ (mem_image_of_mem Sigma.fst b)).within (subset_closure w) (g a b).1⟩

include c lines in
theorem charged_at (q : Listed L x)
    (g : ∀ a ∈ A, a.snd ∈ a.fst.labels ∧ 3 ≤ a.fst.labels.card ∧ a.fst.Charged x) :
    A.card ≤ d^7*weight L x := by
  have u : A.card ≤ 3*weight L x + d^6*(5*weight L x) := by
    refine split_count (fun a _ => Classical.em (x ∈ Cell.part a.fst)) ?_ ?_
    · intro B s h
      by_cases good : Good L x
      · have z : B = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a m
          have v := ((g a (s m)).2.2.wanted good).1
          exact v (winners_eq (a.fst.exact_at (h a m))).symm
        simp [z]
      apply le_trans _ (q.price good)
      exact one_point (x:=x) (K:=winners L x) fun a m => ⟨h a m,
        (g a (s m)).2.2.subset (g a (s m)).1⟩
    · exact fun _ s h => over_link c lines q fun a m =>
        ⟨(g a (s m)).1,(g a (s m)).2.1,(g a (s m)).2.2,h a m⟩
  have e : 3 + 5*d^6 ≤ d^7 := by
    nlinarith only [show 1 ≤ d^6 from one_le_pow₀ c.pos,Nat.mul_le_mul_right (d^6) c.base]
  exact u.trans (by nlinarith only [Nat.mul_le_mul_right (weight L x) e])

include c lines in
theorem charged {Y : ℕ} (pay : Payment L d G Y)
    (g : ∀ a ∈ A, a.snd ∈ a.fst.labels ∧ 3 ≤ a.fst.labels.card ∧ ∃ x, a.fst.Charged x) :
    A.card ≤ d^9 * Y := by
  obtain ⟨W,e,p⟩ := pay.points
  have z : A.card ≤ ∑ x ∈ W, d^7*weight L x := by
    refine pay_by (P:=fun a x => a.fst.Charged x) ?_ ?_
    · intro a m
      obtain ⟨x,h⟩ := (g a m).2.2
      exact ⟨x,show x ∈ (W : Set R3) by rw [e]; exact h.listed,h⟩
    · intro x m
      apply charged_at c lines (show x ∈ {x | Listed L x} by rw [← e]; exact m)
      intro a h
      obtain ⟨u,v⟩ := mem_filter.mp h
      exact ⟨(g a u).1,(g a u).2.1,v⟩
  rw [← mul_sum] at z
  exact (z.trans (Nat.mul_le_mul_left _ p)).trans_eq (by ring)

end Entry

end Voronoi.Arbitrary
