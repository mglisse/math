import Voronoi.LastLeaf.Clock

/-!
# Ordering a row by the leaves of its far endpoint
-/

namespace Voronoi.LastLeaf

open Finset Timeline Endpoint Joint Menu Tickets Lookup Deadline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {y : ι → ℕ} {far : α → Bool}
variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date y)} {A : β → Finset ι}

structure Layout (f : Family u α β) (y : ι → ℕ) : Prop where
  row : ∀ ⦃i j⦄, f.row i = f.row j → (u i < u j ↔ y i < y j)
  far : ∀ i j, vertex f true i = vertex f true j → y i < y j →
    let v := vertex f true i
    f.coord (fun _ => false) v i < f.coord (fun _ => false) v j

def stamp (g : Tree u) (i : ι) :=
  index (univ.image (clock g)) (clock g i)

theorem stamp_lt (g : Tree u) :
    stamp g i < stamp g j ↔ clock g i < clock g j :=
  (index_strict _).lt_iff_lt (mem_image_of_mem _ (mem_univ i))
    (mem_image_of_mem _ (mem_univ j))

def slot (f : Family u α β) (i : ι) := stamp (f.tree (vertex f true i)) i

theorem layout (f : Family u α β) : Layout f (slot f) := by
  constructor
  · intro i j h
    have r : vertex f true i = vertex f true j := by rw [vertex,vertex,h]
    unfold slot
    rw [← r,stamp_lt]
    refine ⟨fun l => clock_strict _ l (f.together true h l.le).2,fun e => ?_⟩
    by_contra! p
    rcases p.eq_or_lt with q|q
    · exact e.ne (clock_eq _ q.symm (f.together true h q.ge).2)
    have w := (f.together true h.symm q.le).2
    rw [← h] at w
    exact e.asymm (clock_strict _ q w)
  · intro i j eq q
    unfold slot at q
    rw [← eq,stamp_lt] at q
    exact clock_order _ q

theorem Layout.eq (s : Layout f y) (h : f.row i = f.row j) :
    u i = u j ↔ y i = y j := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,
    s.row h,s.row h.symm]

end
end Voronoi.LastLeaf
