import Voronoi.OrderedTriples.Totals

/-!
# A cut lies in a single shifted block
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F : Type} {m t : ℕ} [Fintype A] [Fintype F] [AddCommGroup F] {p : Plan A F m}
variable {u v w : A × F} {c e : F × Fin m}

def stamp (p : Plan A F m) (q : Row A F m) : Fin (Fintype.card F) ×ₗ ℕ :=
  toLex (Fintype.equivFin F q.2.2.1,p.visit q.2.1 q.2.2.2)

def time (p : Plan A F m) := number (stamp p)

def Cut (p : Plan A F m) (t : ℕ) (s : F) (r : ℕ) :=
  ∀ {u u' v v' : A × F} {c c' : F × Fin m}, time p (u,v,c) < t → t ≤ time p (u',v',c') →
    c.1 = c'.1 → c.1 = s ∧ p.visit v c.2 ≤ r ∧ r ≤ p.visit v' c'.2

theorem cut (p : Plan A F m) (t : ℕ) : ∃ s r, Cut p t s r := by
  letI : Nonempty (Fin (Fintype.card F) ×ₗ ℕ) := ⟨toLex (Fintype.equivFin F 0,0)⟩
  obtain ⟨k,h⟩ := threshold (stamp p) t
  refine ⟨(Fintype.equivFin F).symm (ofLex k).1,(ofLex k).2,?_⟩
  intro u u' v v' c c' a b e
  obtain ⟨l,r⟩ := h (x:=(u,v,c)) (y:=(u',v',c')) a.le b
  change toLex (Fintype.equivFin F c.1,p.visit v c.2) ≤ toLex (ofLex k) at l
  change toLex (ofLex k) ≤ toLex (Fintype.equivFin F c'.1,p.visit v' c'.2) at r
  rw [←e,Prod.Lex.toLex_le_toLex] at r
  rw [Prod.Lex.toLex_le_toLex] at l
  simp only [Equiv.eq_symm_apply]
  rcases l with x|⟨x,g⟩ <;> rcases r with y|⟨y,j⟩
  · exact (not_lt_of_ge x.le y).elim
  · exact (x.ne y.symm).elim
  · exact (y.ne x.symm).elim
  · exact ⟨x,g,j⟩

end
end Voronoi.OrderedTriples
