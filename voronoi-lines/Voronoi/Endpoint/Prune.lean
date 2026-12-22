import Voronoi.Endpoint.Plot

/-!
# Removing arbitrary nodes increases the number of roots by at most the branching cost
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {ν β : Type} [PartialOrder ν] {u v w z : ν} {d b k R W : ℕ}

namespace Plot

variable {F G H : Plot ν} {s : Finset ν}

def free (F : Plot ν) (s : Finset ν) (u v : ν) : Prop :=
  u ≤ v ∧ v ≤ F.top u ∧ ∀ w, u ≤ w → w ≤ v → w ∉ s

variable [IsWood ν]

theorem clearTop (F : Plot ν) (s : Finset ν) (u : ν) (m : u ∈ F.nodes \ s) :
    ∃ v, F.free s u v ∧ ∀ z, F.free s u z → z ≤ v := by
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  have g : F.free s u u := ⟨le_rfl,F.up a,fun _ l r => le_antisymm r l ▸ n⟩
  obtain ⟨v,h⟩ := exists_maximal (s := F.nodes.filter (F.free s u))
    ⟨u,mem_filter.mpr ⟨a,g⟩⟩
  have p := (mem_filter.mp h.1).2
  refine ⟨v,p,fun z t => ?_⟩
  exact (IsWood.compare t.1 p.1).elim id (h.2 (mem_filter.mpr
    ⟨(F.segment a t.1 t.2.1).1,t⟩))

theorem join (a : u ∈ F.nodes) (m : F.free s u v) (h : F.free s v w) : F.free s u w := by
  refine ⟨m.1.trans h.1,h.2.1.trans_eq (F.segment a m.1 m.2.1).2,fun z l r => ?_⟩
  rcases IsWood.compare l m.1 with e|e
  · exact m.2.2 z l e
  · exact h.2.2 z e r

/-- A new root is either an old root or directly below a deleted node. -/
theorem remove [Fintype ν] (br : Branching ν b) (F : Plot ν) (s : Finset ν) :
    ∃ G : Plot ν, G.Refines F ∧ G.nodes = F.nodes \ s ∧
      G.roots.card ≤ F.roots.card + s.card*b := by
  choose! f first last using F.clearTop s
  have path (u v) (m : u ∈ F.nodes \ s) (l : u ≤ v) (r : v ≤ f u) :
      v ∈ F.nodes \ s ∧ f v = f u := by
    have a := (mem_sdiff.mp m).1
    have p := first u m
    obtain ⟨z,e⟩ := F.segment a l (r.trans p.2.1)
    have t : v ∈ F.nodes \ s := mem_sdiff.mpr ⟨z,p.2.2 _ l r⟩
    refine ⟨t,le_antisymm (last u m _ (join a ?_ (first v t))) (last v t _ ?_)⟩
    · exact ⟨l,r.trans p.2.1,fun i h g => p.2.2 i h (g.trans r)⟩
    · exact ⟨r,p.2.1.trans_eq e.symm,fun i h => p.2.2 i (l.trans h)⟩
  let G : Plot ν := ⟨F.nodes \ s,f,fun m => (first _ m).1,fun m => path _ _ m⟩
  refine ⟨G,⟨sdiff_subset,fun u m => (first u m).2.1⟩,rfl,?_⟩
  let kids := fun v : ν => univ.filter (· ⋖ v)
  have sub : G.roots ⊆ F.roots ∪ s.biUnion kids := by
    intro u h
    obtain ⟨m,e⟩ := mem_roots.mp h
    have a := (mem_sdiff.mp m).1
    rcases (F.up a).eq_or_lt with q|q
    · exact mem_union_left _ (mem_roots.mpr ⟨a,q.symm⟩)
    obtain ⟨v,c,l⟩ := exists_covBy_le_of_lt q
    refine mem_union_right _ (mem_biUnion.mpr ⟨v,?_,mem_filter.mpr ⟨mem_univ _,c⟩⟩)
    by_contra x
    have p : F.free s u v := by
      refine ⟨c.lt.le,l,fun w d t => ?_⟩
      rcases c.eq_or_eq d t with rfl|rfl
      · exact (mem_sdiff.mp m).2
      · exact x
    exact c.lt.not_ge ((last u m v p).trans_eq e)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (Exponent.Storage.union_card_le _ _ (fun v _ => br v)) _))

end Plot

end
end Voronoi.Endpoint
