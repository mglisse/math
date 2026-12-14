import Voronoi.Levels.Start

/-!
# Two different extremities on a pair section
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

variable {W : Set R3} {P : Finset R3} {g : R3 → ℝ}

theorem Cut.move (q : Cut C o t W) (m : ∀ y ∈ W, y ∈ C.part → Motion o g C.part y)
    (a : y ∈ q.sectionSet) (b : y ∈ C.part) :
    (∃ z ∈ q.sectionSet, g z < g y) ∧ (∃ z ∈ q.sectionSet, g y < g z) := by
  obtain ⟨⟨z,u,p,e,l⟩,⟨w,v,r,d,k⟩⟩ := (m y (q.sub a) b _ (q.near y a)).2
  exact ⟨⟨z,u p (e.trans (q.height _ a)),l⟩,⟨w,v r (d.trans (q.height _ a)),k⟩⟩

theorem Cut.extremes (q : Cut C o t W) (c : Continuous g)
    (m : ∀ y ∈ W, y ∈ C.part → Motion o g C.part y) :
    ∃ p ∈ q.sectionSet, ∃ s ∈ q.sectionSet, p ≠ s ∧ p ∉ C.part ∧ s ∉ C.part := by
  obtain ⟨y,a,b⟩ := q.hits
  obtain ⟨p,hp,u⟩ := q.compact.exists_isMinOn ⟨y,a⟩ c.continuousOn
  obtain ⟨s,hs,v⟩ := q.compact.exists_isMaxOn ⟨y,a⟩ c.continuousOn
  refine ⟨p,hp,s,hs,?_,?_,?_⟩
  · obtain ⟨z,k,l⟩ := (q.move m a b).1
    exact fun e => (lt_of_le_of_lt (u k) (l.trans_le (v a))).ne (congrArg g e)
  · intro e
    obtain ⟨z,k,l⟩ := (q.move m hp e).1
    exact (u k).not_gt l
  · intro e
    obtain ⟨z,k,l⟩ := (q.move m hs e).2
    exact (v k).not_gt l

variable [Fintype α]

def Candidate (C : Cell L) (o : R3) (W : Set R3) (t : ℝ) (y : R3) :=
  y ∈ W ∧ y ∈ closure C.part ∧ H o y = t ∧ 3 ≤ mult L y

theorem Start.candidates (h : Start o x C) (r : Ready L o x)
    (lines : Distinct L) (w : W ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[>] (H o x),
      (∃ y, Candidate C o W t y ∧ y ∈ C.part) ∨
      ∃ y z, Candidate C o W t y ∧ Candidate C o W t z ∧ y ≠ z := by
  by_cases n : C.labels.card = 2
  · obtain ⟨g,b,u⟩ := h.motion r n
    obtain ⟨V,l,m⟩ := u.exists_mem
    filter_upwards [cuts h.minimum.1 h.off (inter_mem w l) (h.strict r lines)] with t c
    obtain ⟨q⟩ := c
    obtain ⟨p,hp,s,hs,e,f,k⟩ := q.extremes b (fun y a => m y a.2)
    have good (y) (a : y ∈ q.sectionSet) (d : y ∉ C.part) : Candidate C o W t y := by
      refine ⟨(q.sub a).1,q.reached a,q.height _ a,?_⟩
      exact lt_of_not_ge (fun sm => d (h.pair (q.reached a) sm).2)
    exact .inr ⟨_,_,good _ hp f,good _ hs k,e⟩
  · filter_upwards [cuts h.minimum.1 h.off w (h.strict r lines)] with t c
    obtain ⟨q⟩ := c
    obtain ⟨y,a,b⟩ := q.hits
    exact .inl ⟨y,⟨q.sub a,q.reached a,q.height _ a,
      lt_of_not_ge fun sm => n (h.pair (q.reached a) sm).1⟩,b⟩

end Voronoi.Levels
