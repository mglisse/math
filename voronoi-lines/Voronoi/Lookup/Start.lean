import Voronoi.Lookup.Offer

/-!
# Intervals enter a class through its time leaf
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

theorem shorten (x : f.Linked v i w) (y : f.Linked v j w) (q : u i ≤ u j) :
    f.Linked v i j :=
  ⟨q,x.2.trans ((f.tree v).earlier q le_rfl y.1 y.2).symm⟩

theorem longer (x : f.Linked v i j) (y : f.Linked v j w) : f.Linked v i w :=
  ⟨x.1.trans y.1,x.2.trans ((f.tree v).earlier x.1 le_rfl y.1 y.2)⟩

theorem turn (x : f.Linked v i j) (g : u j = u i) : f.Linked v j i := by
  refine ⟨g.le,?_⟩
  rw [g]
  exact x.2.symm

theorem same (a : Bool) (x : f.row i = f.row j) (l : u i ≤ u j) :
    f.Linked (vertex f a j) i j := by
  rw [vertex,← x]
  exact f.together a x l

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset ι} {A : β → Finset ι}

theorem before (x : f.Linked v i j) (l : u i < u j) (d) :
    f.coord d v i < f.coord d v j := (f.tree v).precedes _ l x.2

def leaf (f : Family u α β) (v : α) (j : ι) :=
  univ.filter fun k => u k = u j ∧ f.Linked v k j

omit [LinearOrder ι] in
theorem leaf_self (f : Family u α β) (v : α) (j : ι) : (leaf f v j).Nonempty :=
  ⟨j,mem_filter.mpr ⟨mem_univ _,rfl,le_rfl,rfl⟩⟩

omit [LinearOrder ι] in
theorem into (x : f.Linked v j i) (h : w ∈ leaf f v j) : f.Linked v w i :=
  longer (mem_filter.mp h).2.2 x

theorem inside (x : i ∈ leaf f v w) (y : j ∈ leaf f v w)
    (l : i ≤ j) (d) : f.coord d v i ≤ f.coord d v j := by
  obtain ⟨_,m,s⟩ := mem_filter.mp x
  obtain ⟨_,n,r⟩ := mem_filter.mp y
  have g := m.trans n.symm
  exact (f.tree v).local_order _ g (shorten s r g.le).2 l

end
end Voronoi.Lookup
