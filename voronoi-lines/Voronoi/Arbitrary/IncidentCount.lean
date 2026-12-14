import Voronoi.Arbitrary.Scope

/-!
# Incident components that reach the chosen sphere
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}


variable [Fintype α] {C : Cell L} {A : Finset (Cell L)} {Z : Rep α → R3} {K : Finset α}
variable {Y : Finset R3}

theorem in_high_list (e : (Y : Set R3) = {y | High L x t K y}) :
    y ∈ Y ↔ High L x t K y := by
  change y ∈ (Y : Set R3) ↔ _
  rw [e]
  rfl

theorem large_count (e : (Y : Set R3) = {y | High L x t K y})
    (f : ∀ C ∈ A, Located C x t K)
    (u : ∀ C ∈ A, 3 ≤ C.labels.card) : A.card ≤ ∑ y ∈ Y, mass L K y := by
  have p := card_le_mass (A:=Y) (mass:=mass L K)
    fun _ m => lt_of_lt_of_le (by decide) ((in_high_list e).mp m).2.2.1
  refine le_trans (pay_one (P:=fun C y => y ∈ C.part) ?_ ?_) p
  · intro C m
    obtain ⟨y,h,r⟩ := (f C m).meets
    refine ⟨y,(in_high_list e).mpr ((f C m).high (subset_closure h) r ?_),h⟩
    rw [mult,winners_eq (C.exact_at h)]
    exact u C m
  · exact fun _ _ _ _ _ _ h g => Cell.common h g

variable [Nonempty α]
variable (link : Link L x t Z) (c : Allowance (Fintype.card α) d G)

include link c in
theorem Link.free_pairs (f : ∀ C ∈ A, Located C x t K)
    (n : ∀ C ∈ A, C.labels.card = 2)
    (u : ∀ C ∈ A, ¬ ∃ y, High L x t K y ∧ y ∈ closure C.part) :
    A.card ≤ 2*d*K.card*d := by
  have p : (A.image Cell.labels).card ≤ 2*d*K.card := by
    apply link.pairs c
    intro S m
    obtain ⟨C,a,rfl⟩ := mem_image.mp m
    exact ⟨(f C a).sub,(f C a).visible (n C a)⟩
  refine le_trans (pay_image Cell.labels ?_) (Nat.mul_le_mul_right d p)
  intro S m
  obtain ⟨C,a,rfl⟩ := mem_image.mp m
  apply Cell.uncut_bound (c.tags.sect L C.labels ((n C a).le.trans (by decide)) x t)
  intro D h
  obtain ⟨b,e⟩ := mem_filter.mp h
  rw [← e]
  exact (f D b).uncut (n D b) (u D b)

include link c in
theorem Link.at_high (q : High L x t K y)
    (f : ∀ C ∈ A, Located C x t K)
    (n : ∀ C ∈ A, C.labels.card = 2)
    (u : ∀ C ∈ A, y ∈ closure C.part) :
    A.card ≤ 2*d*mass L K y*4 := by
  have p : (A.image Cell.labels).card ≤ 2*d*(group L K y).card := by
    apply link.pairs c
    intro S m
    obtain ⟨C,a,rfl⟩ := mem_image.mp m
    exact ⟨(f C a).within (u C a),(f C a).visible (n C a)⟩
  refine le_trans (pay_image Cell.labels ?_) (Nat.mul_le_mul_right 4 p)
  intro S m
  obtain ⟨C,a,rfl⟩ := mem_image.mp m
  apply pair_cost (n C a) ((f C a).within (u C a) |>.trans group_win) q.2.1
    (link.slice.clear _ q.1)
  intro D h
  exact ⟨(mem_filter.mp h).2,u D (mem_filter.mp h).1⟩

include link c in
theorem Link.cut_pairs (e : (Y : Set R3) = {y | High L x t K y})
    (f : ∀ C ∈ A, Located C x t K)
    (n : ∀ C ∈ A, C.labels.card = 2)
    (u : ∀ C ∈ A, ∃ y, High L x t K y ∧ y ∈ closure C.part) :
    A.card ≤ 8*d*(∑ y ∈ Y, mass L K y) := by
  have p : A.card ≤ ∑ y ∈ Y, 2*d*mass L K y*4 := by
    refine pay_by (P:=fun C y => y ∈ closure C.part) ?_ ?_
    · intro C m
      obtain ⟨y,g,h⟩ := u C m
      exact ⟨y,(in_high_list e).mpr g,h⟩
    · intro y m
      exact link.at_high c ((in_high_list e).mp m)
        (fun _ a => f _ (mem_filter.mp a).1) (fun _ a => n _ (mem_filter.mp a).1)
        (fun _ a => (mem_filter.mp a).2)
  rw [← sum_mul,← mul_sum] at p
  exact p.trans_eq (by ring)



include link c in
theorem Link.incident_count (f : ∀ C ∈ A, Located C x t K) :
    A.card ≤ d^8*K.card := by
  obtain ⟨Y,e,p⟩ := link.high_list c K
  have g : A.card ≤ d^6*K.card + (2*d*K.card*d + 8*d*(d^6*K.card)) := by
    refine split_count (P:=fun C => 3 ≤ C.labels.card) (Q:=fun C => C.labels.card = 2)
      (fun C m => by have := (f C m).many; omega) ?_ ?_
    · exact fun _ s h => (large_count e (fun _ m => f _ (s m)) h).trans p
    · intro B sub n
      let F (C : Cell L) := ∃ y, High L x t K y ∧ y ∈ closure C.part
      refine split_count (fun C _ => (Classical.em (F C)).symm) ?_ ?_
      · exact fun _ s => link.free_pairs c (fun _ m => f _ (sub (s m))) (fun _ m => n _ (s m))
      · exact fun _ s h => (link.cut_pairs c e (fun _ m => f _ (sub (s m)))
          (fun _ m => n _ (s m)) h).trans (Nat.mul_le_mul_left _ p)
  have a : d^6 + (2*d^2 + 8*d^7) ≤ d^8 := by
    nlinarith only [Nat.pow_le_pow_right c.pos (by decide : 2 ≤ 7),
      Nat.pow_le_pow_right c.pos (by decide : 6 ≤ 7),Nat.mul_le_mul_right (d^7) c.base]
  exact g.trans (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ a))


end Voronoi.Arbitrary
