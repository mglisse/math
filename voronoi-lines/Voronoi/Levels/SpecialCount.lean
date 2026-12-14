import Voronoi.Levels.Special

/-!
# Charging the features assigned to listed points
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

variable [Fintype α] [Nonempty α] {P : Finset R3}
  (c : Allowance (Fintype.card α) d G) (lines : Distinct L)

def ViaCheap (C : Cell L) := ∃ x, Cheap L x ∧ x ∈ closure C.part

include c lines in
theorem via_cheap (h : ∀ C ∈ A, ViaCheap C) :
    A.card ≤ d^12 * (G * (Fintype.card α)^2) := by
  choose f g k using fun C : ↥A => h C C.property
  let W := Finset.univ.image f
  have sm := cheap_weight c lines (W:=W) (by
    intro x m
    obtain ⟨C,_,rfl⟩ := mem_image.mp m
    exact g _)
  have pay : A.card ≤ ∑ x ∈ W, d^9 * mult L x := by
    refine pay_by (P:=fun C x => x ∈ closure C.part) ?_ ?_
    · intro C m
      exact ⟨_,mem_image_of_mem f (Finset.mem_univ ⟨C,m⟩),k ⟨C,m⟩⟩
    · intro x _
      exact Cell.approaching c lines fun _ m => (mem_filter.mp m).2
  rw [← Finset.mul_sum] at pay
  exact (pay.trans (Nat.mul_le_mul_left _ sm)).trans_eq (by ring)

namespace Sections

variable (layers : Sections L o P)

include c lines in
theorem small_at (h : ∀ C ∈ A, layers.SmallAt C) :
    A.card ≤ d^11 * (G * (Fintype.card α)^2) := by
  choose f g k using fun C : ↥A => h C C.property
  let Y := Finset.univ.image f
  have q : Ends L P Y := by
    apply layers.selected_ends
    intro a m
    obtain ⟨C,_,rfl⟩ := mem_image.mp m
    exact g _
  have pay : A.card ≤ ∑ a ∈ Y, d^9 * mult L a.2 := by
    refine pay_by (P:=fun C (a : R3 × R3) => a.2 ∈ closure C.part) ?_ ?_
    · intro C m
      exact ⟨_,mem_image_of_mem f (Finset.mem_univ ⟨C,m⟩),k ⟨C,m⟩⟩
    · intro a _
      exact Cell.approaching c lines fun _ m => (mem_filter.mp m).2
  rw [← Finset.mul_sum] at pay
  exact (pay.trans (Nat.mul_le_mul_left _ (q.total c lines))).trans_eq (by ring)

include c lines layers in
theorem starts (h : ∀ C ∈ A, ∃ x ∈ P, Start o x C) :
    A.card ≤ P.card + d^11 * (G * (Fintype.card α)^2) := by
  have g (C) (m : C ∈ A) : layers.LargeAt C ∨ layers.SmallAt C := by
    obtain ⟨x,n,t⟩ := h C m
    exact layers.covers_all n t
  exact split_count g (fun _ _ => layers.large_at) (fun _ _ => layers.small_at c lines)

end Sections

omit [Fintype α] [Nonempty α] in
theorem at_listed (h : ∀ C ∈ A, ∃ x ∈ P, x ∈ C.part) : A.card ≤ P.card :=
  pay_one h fun _ _ _ _ _ _ => Cell.common

theorem classify (o : R3) (e : (P : Set R3) = {x | Listed L x}) (C : Cell L) :
    C.labels.card = 1 ∨ ViaCheap C ∨ (2 ≤ C.labels.card ∧ (active o C).card ≤ 2) ∨
    Ordinary o C ∨ (∃ x ∈ P, x ∈ C.part) ∨ ∃ x ∈ P, Start o x C := by
  have l := bottom o C
  have p := Finset.card_pos.mpr C.win.nonempty
  by_cases a : C.labels.card = 1
  · exact .inl a
  have q : 2 ≤ C.labels.card := by omega
  right
  by_cases d : Common L C.labels (base o C)
  · obtain ⟨y,z,b⟩ := shared q l.1 d
    exact .inl ⟨y,cheap_zero z,b⟩
  rcases le_or_gt (active o C).card 2 with s|s
  · exact .inr (.inl ⟨q,s⟩)
  by_cases h : Listed L (base o C)
  · have m : base o C ∈ P := by
      change base o C ∈ (P : Set R3)
      rw [e]
      exact h
    rcases cheap_or_rich h with f|⟨r,k⟩
    · exact .inl ⟨_,f,l.1⟩
    right; right; right
    by_cases b : base o C ∈ C.part
    · exact .inl ⟨_,m,b⟩
    · exact .inr ⟨_,m,q,d,l,b,r,k⟩
  · exact .inr (.inr (.inl (ordinary s d h)))

end Voronoi.Levels
