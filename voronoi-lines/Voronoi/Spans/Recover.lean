import Voronoi.Spans.Reading

/-!
# Deleting the head of the earliest available arc
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable (f : Flow B C D)
variable {H : α × α → Finset ι} {R : Finset (ι × Finset α)}

theorem arcs_mono (a : ι → ι) (i : ι) (s : T ⊆ S) :
    arcs f a i T ⊆ arcs f a i S := by
  intro d m
  obtain ⟨c,l,r,t⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨c,s l,s r,t⟩

theorem recover (v : Visits g a B) (p : Supplies g a (points f) R)
    (s : S ⊆ g i) (q : 2 ≤ S.card) : Readable f a i S R := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (arcs f a i S).Nonempty
    · rcases q.eq_or_lt with b|b
      · exact read_pair f v b.symm h
      obtain ⟨d,m,w⟩ := exists_min_image _ Prod.fst h
      obtain ⟨l,r,ne,early,live⟩ := (mem_filter.mp m).2
      have count := card_erase_of_mem r
      obtain ⟨t,T,mt,pt,ct,gen,u,z⟩ :=
        ih _ (erase_ssubset r) ((erase_subset _ _).trans s) (by omega)
      have bound : d.1 ≤ t := by
        rcases z with l|⟨d',m',e⟩
        · exact early.trans l
        exact (w _ (arcs_mono f _ _ (erase_subset _ _) m')).trans_eq e
      refine ⟨t,T,mt,pt,by omega,?_,u,?_⟩
      · rw [show S.card - T.card = (S.erase d.2.2).card - T.card + 1 by omega]
        exact add_head gen l r ne (live _ bound u)
      · rcases z with l|⟨d',m',e⟩
        · exact .inl l
        exact .inr ⟨d',arcs_mono f _ _ (erase_subset _ _) m',e⟩
    exact read_points f v p s q h

end
end Voronoi.Spans
