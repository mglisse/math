import Voronoi.OrderedTriples.Live

/-!
# Only stars and one split inspection in the other two roles
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F : Type} {m t : ℕ} [Fintype A] [Fintype F] [AddCommGroup F] {p : Plan A F m}
variable {u v w : A × F} {c e : F × Fin m}

theorem stars (p : Plan A F m) (t : ℕ) (u : A × F) (c e : F × Fin m)
    (a : across (triples p) (time p) t (fun v => (u,v,c)))
    (b : across (triples p) (time p) t (fun v => (u,v,e))) : c = e := by
  obtain ⟨s,r,h⟩ := cut p t
  obtain ⟨v,w,i,j,l,k⟩ := a
  obtain ⟨v',w',i',j',l',k'⟩ := b
  obtain ⟨g,f,d⟩ := h l k rfl
  obtain ⟨g',f',d'⟩ := h l' k' rfl
  have x := g.trans g'.symm
  have u₁ : mates p.link (back c.1 u) v := member.mp i
  have u₂ : mates p.link (back c.1 u) w := member.mp j
  have u₃ : mates p.link (back c.1 u) v' := by rw [x]; exact member.mp i'
  have u₄ : mates p.link (back c.1 u) w' := by rw [x]; exact member.mp j'
  refine Prod.ext x (Fin.ext (le_antisymm ?_ ?_))
  · exact le_of_not_gt fun lt => (p.separate u₄ u₁ lt c.2.isLt).not_ge (f.trans d')
  · exact le_of_not_gt fun lt => (p.separate u₂ u₃ lt e.2.isLt).not_ge (f'.trans d)

theorem single (p : Plan A F m) (t : ℕ) (v : A × F) (c : F × Fin m) (w : A × F)
    (e : F × Fin m)
    (a : across (triples p) (time p) t (fun u => (u,v,c)))
    (b : across (triples p) (time p) t (fun u => (u,w,e))) : v = w ∧ c = e := by
  obtain ⟨s,r,h⟩ := cut p t
  obtain ⟨_,_,_,_,l,k⟩ := a
  obtain ⟨_,_,_,_,l',k'⟩ := b
  obtain ⟨g,f,d⟩ := h l k rfl
  obtain ⟨g',f',d'⟩ := h l' k' rfl
  have n := p.unique c.2.isLt e.2.isLt ((f.antisymm d).trans (f'.antisymm d').symm)
  exact ⟨n.1,Prod.ext (g.trans g'.symm) (Fin.ext n.2)⟩

end
end Voronoi.OrderedTriples
