import Voronoi.Schedules.Reduction

/-!
# Disjoint copies give all positive multiples of the size
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section


variable {A F : Type} {m : ℕ}

def Plan.copies [Fintype A] [Fintype F] (p : Plan A F m) (B : Type) [Fintype B] :
    Plan A (F × B) m where
  pos := p.pos
  link := extra p B
  visit := dates m (fun v i => p.visit (strip v) i)
  unique a b e := dates_inj a b e
  separate a b l j :=
    dates_lt (l.trans j) j (p.separate (strip_edge a) (strip_edge b) l j)
  trees t := by
    obtain ⟨k,h⟩ := threshold (fun x : (A × F × B) × Fin m =>
      p.visit (strip x.1) x.2) t
    refine (p.trees k).pull strip strip ?_
      (fun _ _ _ a b e => together e ((same a.1).trans (same b.1).symm))
      (fun _ _ _ a b e => together e ((same a.1).symm.trans (same b.1)))
    intro u v a
    refine ⟨strip_edge a.1,?_⟩
    have hm : m - 1 < m := by have := p.pos; omega
    obtain ⟨_,l,r⟩ := a
    rw [dates,dif_pos p.pos] at l
    rw [dates,dif_pos hm] at r
    exact h l r

theorem many_plans (A : Type) [Fintype A] [AddCommGroup A] (r k : ℕ) (hk : 0 < k) :
    ∃ (F : Type) (_ : Fintype F) (_ : AddCommGroup F),
      Fintype.card A * Fintype.card F = growth (Fintype.card A) r * k ∧
        Nonempty (Plan A F (2^r)) := by
  obtain ⟨F,_,_,e,⟨p⟩⟩ := plans A r
  letI : NeZero k := ⟨hk.ne'⟩
  exact ⟨F × Fin k,inferInstance,inferInstance,
    by rw [Fintype.card_prod,Fintype.card_fin,←mul_assoc,e],⟨p.copies (Fin k)⟩⟩

end
end Voronoi.Schedules
