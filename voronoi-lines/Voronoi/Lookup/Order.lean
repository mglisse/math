import Voronoi.Joint.Cost
import Voronoi.Menu.Storage
import Voronoi.Tickets.Keys

/-!
# Using one slot per mark at each vertex
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset ι} {A : β → Finset ι}

def vertex (f : Family u α β) (a : Bool) (i : ι) := side a (f.port (f.row i))

structure Order (f : Family u α β) (d : α → Bool) where
  slot : α → ι ≃ ι
  sorted : ∀ v i j, slot v i ≤ slot v j ↔ f.coord d v i ≤ f.coord d v j

theorem order [Fintype α] (f : Family u α β) (d : α → Bool) : Nonempty (Order f d) := by
  obtain ⟨g,y⟩ := lineGrid (p:=f.coord d) fun x => (f.tree x).injective _
  exact ⟨g.clock,y⟩

namespace Order

variable (o : Order f d)

theorem less (v i j) : o.slot v i < o.slot v j ↔ f.coord d v i < f.coord d v j := by
  rw [← not_le,← not_le (a:=f.coord d v _),o.sorted]

theorem same_row (a : Bool) (y : f.row i = f.row j) (l : u i < u j) :
    o.slot (vertex f a i) i < o.slot (vertex f a i) j :=
  (o.less ..).mpr (f.increasing d a y l)

theorem linked (q : f.Linked v i j) (l : u i < u j) :
    o.slot v i < o.slot v j :=
  (o.less ..).mpr ((f.tree v).precedes _ l q.2)

def marks (P : α → Finset ι) (x : α) := (P x).image (o.slot x).symm

theorem marked : i ∈ o.marks P v ↔ o.slot v i ∈ P v := by
  simp [marks,Equiv.symm_apply_eq]

theorem weight_marks [Fintype α] (P : α → Finset ι) : weight (o.marks P) = weight P :=
  sum_congr rfl fun x _ => card_image_of_injective _ (o.slot x).symm.injective

theorem funds (x y : ι) (q : o.slot v x < o.slot v y)
    (s : Separated ((A e).image (o.slot v)) (P v)) (mx : x ∈ A e) (my : y ∈ A e) :
    ∃ k ∈ o.marks P v, f.coord d v x ≤ f.coord d v k ∧ f.coord d v k ≤ f.coord d v y := by
  obtain ⟨k,m,l,h⟩ := s _ (mem_image_of_mem _ mx) _ (mem_image_of_mem _ my) q
  exact ⟨_,mem_image_of_mem (o.slot v).symm m,by
    simp only [← o.sorted,Equiv.apply_symm_apply]; exact ⟨l,h⟩⟩

end Order

end
end Voronoi.Lookup
