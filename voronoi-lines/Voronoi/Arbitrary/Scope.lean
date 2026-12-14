import Voronoi.Arbitrary.Neighbors

/-!
# A common label set for features charged at a center
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}


variable [Fintype α] {C : Cell L} {A : Finset (Cell L)} {Z : Rep α → R3} {K : Finset α}

/-- The exact set is small enough to use K. Every larger tie along the
section is also covered by K or is a tie of all winners at the center. -/
structure Located (C : Cell L) (x : R3) (t : ℝ) (K : Finset α) : Prop where
  many : 2 ≤ C.labels.card
  sub : C.labels ⊆ K
  meets : ∃ y ∈ C.part, dist y x = t
  scope : ∀ y, dist y x = t → y ∈ closure C.part →
    winners L y ⊆ K ∨ winners L y = winners L x

theorem Located.within (g : Located C x t K) (m : y ∈ closure C.part) :
    C.labels ⊆ group L K y :=
  Finset.subset_inter g.sub ((C.weak_at m).subset (exact_winners _ _))

theorem Located.high (g : Located C x t K) (m : y ∈ closure C.part)
    (r : dist y x = t) (u : 3 ≤ mult L y) : High L x t K y := by
  refine ⟨r,u,g.many.trans (Finset.card_le_card (g.within m)),?_⟩
  rcases g.scope y r m with a|b
  · exact .inl (u.trans (Finset.card_le_card (Finset.subset_inter a (Finset.Subset.refl _))))
  · exact .inr b

theorem Located.visible (g : Located C x t K) (q : C.labels.card = 2) :
    Visible L x t C.labels := by
  obtain ⟨y,m,r⟩ := g.meets
  exact ⟨q,y,r,C.exact_at m⟩

theorem Located.uncut (g : Located C x t K) (q : C.labels.card = 2)
    (h : ¬ ∃ y, High L x t K y ∧ y ∈ closure C.part) : C.Uncut (Sect L C.labels x t) := by
  obtain ⟨y,m,r⟩ := g.meets
  refine ⟨fun _ a => a.1,⟨y,⟨(C.exact_at m).tied,r⟩,m⟩,?_⟩
  intro z a b
  have n : mult L z < 3 := lt_of_not_ge fun u => h ⟨_,g.high b a.2 u,b⟩
  have f : C.labels = winners L z :=
    Finset.eq_of_subset_of_card_le ((C.weak_at b).subset (exact_winners _ _))
      (by rw [q]; exact Nat.le_of_lt_succ n)
  rw [f]
  exact exact_winners _ _

variable [Nonempty α]

theorem Link.scope (link : Link L x t Z) (q : Listed L x)
    (f : ∀ C ∈ A, C.Charged x ∧ x ∉ C.part) :
    ∃ K : Finset α, K.card ≤ 5*weight L x ∧ ∀ C ∈ A, Located C x t K := by
  by_cases h : Good L x
  · refine ⟨nearby L x t,by rw [h.price]; exact link.nearby_size h,?_⟩
    intro C hc
    obtain ⟨g,n⟩ := f C hc
    obtain ⟨ne,i,hi,m⟩ := g.wanted h
    obtain ⟨y,a,r⟩ := link.slice.meets C g.reached n
    have e := winners_eq (C.exact_at a)
    have b : winners L y ⊆ nearby L x t :=
      link.proper_sub r (by rwa [e]) m (by rwa [e])
    refine ⟨g.many,by rwa [← e],⟨y,a,r⟩,?_⟩
    intro z u w
    by_cases v : winners L z = winners L x
    · exact .inr v
    exact .inl (link.proper_sub u v m ((C.weak_at w).subset (exact_winners _ _) hi))
  · have a := q.price h
    unfold mult at a
    refine ⟨winners L x,by omega,?_⟩
    intro C hc
    obtain ⟨g,n⟩ := f C hc
    exact ⟨g.many,g.subset,link.slice.meets C g.reached n,
      fun _ r _ => .inl (link.slice.sub r)⟩


end Voronoi.Arbitrary
