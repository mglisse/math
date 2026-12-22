import Voronoi.Endpoint.Jumps

/-!
# Selecting disjoint transitions after many simultaneous changes
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {ν β : Type} [PartialOrder ν] {u v w z : ν} {d b k R W : ℕ}

namespace Plot

variable {F G H : Plot ν} {s : Finset ν}
variable {f : Bool → ν → ℕ} {a : Bool}

def First (F : Plot ν) (f : Bool → ν → ℕ) (u : ν) :=
  ∀ v, u < v → v ≤ F.top u → F.count f v < F.count f u

/-- A transition goes from a first node of one count to a first node
of the next count in the same portion. -/
structure Link (F : Plot ν) (f : Bool → ν → ℕ) (u v : ν) : Prop where
  mem : v ∈ F.nodes
  below : v < u
  bound : u ≤ F.top v
  change : Jump f v u
  between : ∀ w, v < w → w ≤ u → F.count f w ≤ F.count f u

def flags (F : Plot ν) (f : Bool → ν → ℕ) (k : ℕ) :=
  F.nodes.filter fun u => k ≤ F.count f u ∧ F.First f u ∧ ∃ v, F.Link f u v

theorem mem_flags : u ∈ F.flags f k ↔
    u ∈ F.nodes ∧ k ≤ F.count f u ∧ F.First f u ∧ ∃ v, F.Link f u v := mem_filter

theorem Link.disjoint (a : F.First f u) (b : F.Link f w z)
    (l : z < u) (r : u ≤ w) : u = w := by
  by_contra x
  have t := (F.segment b.mem l.le (r.trans b.bound)).2
  exact (a w (lt_of_le_of_ne r x) (b.bound.trans_eq t.symm)).not_ge (b.between _ l r)

variable [IsWood ν]

theorem first_at (m : u ∈ F.nodes) (p : k ≤ F.count f u) :
    ∃ v, u ≤ v ∧ v ≤ F.top u ∧ F.count f v = k ∧ F.First f v := by
  let T := F.nodes.filter fun v => u ≤ v ∧ v ≤ F.top u ∧ k ≤ F.count f v
  obtain ⟨v,h⟩ := exists_maximal (s := T)
    ⟨u,mem_filter.mpr ⟨m,le_rfl,F.up m,p⟩⟩
  obtain ⟨a,l,r,q⟩ := mem_filter.mp h.1
  have e := (F.segment m l r).2
  have low (z : ν) (d : v < z) (t : z ≤ F.top v) : F.count f z < k := by
    by_contra! w
    exact d.not_ge (h.2 (mem_filter.mpr
      ⟨(F.segment a d.le t).1,l.trans d.le,t.trans_eq e,w⟩) d.le)
  refine ⟨v,l,r,le_antisymm ?_ q,fun z d t => (low z d t).trans_le q⟩
  by_contra! big
  obtain ⟨z,d,t,_,w⟩ := predecessor a big
  exact (low z d t).not_ge w

theorem transition (ord : Ordered f) (m : u ∈ F.nodes) (l : u ≤ v) (r : v ≤ F.top u)
    (p : F.count f v < F.count f u) (a : F.First f v) : ∃ w, F.Link f v w := by
  obtain ⟨w,i,j,e,d⟩ := first_at m p
  have mw := (F.segment m i j).1
  have x := (F.segment m i j).2
  have y := (F.segment m l r).2
  have t1 : w < v := by
    rcases IsWood.compare i l with q|q
    · exact lt_of_le_of_ne q (fun h => by rw [h] at e; omega)
    have h := earlier ord (F.segment m l r).1 q (j.trans_eq y.symm)
    omega
  have e1 : F.count f v < F.count f w := by omega
  obtain ⟨z,k,h,c,g⟩ := predecessor mw e1
  have b : z ≤ v := by
    rcases IsWood.compare k.le t1.le with q|q
    · exact q
    exact (q.eq_or_lt).elim (fun h => h.ge)
      (fun p => ((a _ p (h.trans_eq (x.trans y.symm))).not_ge g).elim)
  refine ⟨w,mw,t1,r.trans_eq x.symm,fun i => (c i).trans_le (ord i b),?_⟩
  intro z l1 r1
  have := d _ l1 (r1.trans ((F.up (F.segment m l r).1).trans_eq (y.trans x.symm)))
  omega

end Plot

end
end Voronoi.Endpoint
