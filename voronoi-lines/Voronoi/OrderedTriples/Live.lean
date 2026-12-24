import Voronoi.OrderedTriples.Cuts

/-!
# All repeated pairs of the first two roles occur in one live forest
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F : Type} {m t : ℕ} [Fintype A] [Fintype F] [AddCommGroup F] {p : Plan A F m}
variable {u v w : A × F} {c e : F × Fin m}

variable {s : F} {r : ℕ}

omit [Fintype A] [Fintype F] [AddCommGroup F] in
theorem first_le_visit {a : A × F} (l : mates p.link a v) (i : Fin m) :
    p.visit v 0 ≤ p.visit v i := by
  rcases Nat.eq_zero_or_pos i.val with e|e
  · rw [e]
  · exact (p.separate l l e i.isLt).le

theorem Cut.live (h : Cut p t s r)
    (a : across (triples p) (time p) t (fun c => (u,v,c))) :
    mates p.link (back s u) v ∧ present p.visit m r v := by
  obtain ⟨c,e,i,j,g,b⟩ := a
  obtain ⟨k,l,w⟩ := h g b ((uv.mp i).trans (uv.mp j).symm)
  have f : mates p.link (back s u) v := by rw [←k]; exact member.mp i
  exact ⟨f,(first_le_visit f c.2).trans l,w.trans (p.before_last v e.2.isLt)⟩

theorem live_forest (p : Plan A F m) (t : ℕ) :
    (graph fun u v => across (triples p) (time p) t (fun c => (u,v,c))).IsAcyclic := by
  obtain ⟨s,r,h⟩ := cut p t
  exact ((p.trees r).pull (back s) id (fun _ _ => h.live)
    (fun _ _ _ _ _ => id) (fun _ _ _ _ _ e => back_inj s e)).acyclic

end
end Voronoi.OrderedTriples
