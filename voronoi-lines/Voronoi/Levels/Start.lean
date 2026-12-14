import Voronoi.Levels.Motion
import Voronoi.Levels.Sections

/-!
# A minimum at a multiple tie is locally strict
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

variable [Fintype α] {W : Set R3} {P : Finset R3} {g : R3 → ℝ}

structure Start (o x : R3) (C : Cell L) : Prop where
  many : 2 ≤ C.labels.card
  diff : ¬ Common L C.labels x
  minimum : Minimum o (closure C.part) x
  off : x ∉ C.part
  rich : Rich L (winners L x) x
  large : 12 ≤ mult L x

theorem Start.sub (h : Start o x C) (m : y ∈ closure C.part) :
    C.labels ⊆ winners L y ∧ ¬ Common L (winners L y) x := by
  have b := (C.weak_at m).subset (exact_winners _ _)
  exact ⟨b,fun c => h.diff (c.mono b)⟩

theorem Start.pair (h : Start o x C) (m : y ∈ closure C.part) (q : mult L y ≤ 2) :
    C.labels.card = 2 ∧ y ∈ C.part := by
  have eq := Finset.eq_of_subset_of_card_le (h.sub m).1 (q.trans h.many)
  exact ⟨le_antisymm ((Finset.card_le_card (h.sub m).1).trans q) h.many,
    C.closed m (by rw [eq]; exact exact_winners _ _)⟩

theorem on_feature (ne : C.labels.Nonempty) (m : y ∈ C.part) (h : Motion o g (ties L C.labels) y) :
    Motion o g C.part y := by
  have ex := C.exact_at m
  have f : ∀ᶠ z in 𝓝 y, z ∈ ties L C.labels → z ∈ C.part := by
    filter_upwards [C.relative_open m,outside_near ex] with z b q t
    exact b (Exact.of_ties ne t q)
  intro V n
  obtain ⟨⟨z,⟨u,v⟩,a,b⟩,⟨p,⟨q,r⟩,c,d,e⟩,⟨x,⟨k,l⟩,s,t,w⟩⟩ := h _ (inter_mem n f)
  exact ⟨⟨_,u,v a,b⟩,⟨_,q,r c,d,e⟩,⟨_,k,l s,t,w⟩⟩

theorem Start.motion (h : Start o x C) (r : Ready L o x) (q : C.labels.card = 2) :
    ∃ g, Continuous g ∧ ∀ᶠ y in 𝓝 x, y ∈ C.part → Motion o g C.part y := by
  obtain ⟨g,u,v⟩ := pair_motion r (exact_winners _ _).tied h.rich q
    (h.sub h.minimum.1).1 h.diff
  refine ⟨g,u,?_⟩
  filter_upwards [v] with y m e
  exact on_feature (card_pos.mp (by omega)) e (m (C.exact_at e).tied)

theorem Start.strict (h : Start o x C) (r : Ready L o x) (lines : Distinct L) :
    ∀ᶠ y in 𝓝 x, y ∈ closure C.part → y ≠ x → H o x < H o y := by
  have k : ∀ᶠ y in 𝓝 x, C.labels.card = 2 → y ∈ C.part →
      ∃ z ∈ C.part, H o z < H o y := by
    by_cases q : C.labels.card = 2
    · obtain ⟨_,_,m⟩ := h.motion r q
      filter_upwards [m] with y a _ e
      obtain ⟨z,_,u,d⟩ := (a e Set.univ univ_mem).1
      exact ⟨z,u,d⟩
    · exact Eventually.of_forall fun _ f => (q f).elim
  filter_upwards [k,isolate_many r lines] with y s a m e
  refine (h.minimum.bound m).lt_of_ne ?_
  intro g
  rcases le_or_gt (mult L y) 2 with sm|n
  · obtain ⟨q,t⟩ := h.pair m sm
    obtain ⟨z,b,u⟩ := s q t
    exact (h.minimum.bound (subset_closure b)).not_gt (u.trans_eq g.symm)
  exact e (a g.symm n (h.sub m).2)

end Voronoi.Levels
