import Voronoi.Links.Isolated

/-!
# A record gives an isolated meeting at a feasible point
-/

namespace Voronoi.Links

open Finset Filter Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors
open scoped Classical Topology
noncomputable section

variable {α : Type} [LinearOrder α] [Fintype α] {L : α → Site R3}
variable {M U F G : Finset (Finset α)} {S T W : Finset α}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α} {i j k l : α}
variable {n m d r s p h : ℕ} {f : ℕ → ℕ}

open Envelope
variable {C : Sheet} {t z : ℝ}

theorem separated (h : Tested L M X c) (u : W ∈ part L M X e) :
    (L e.1).foot (X W) ≠ (L e.2).foot (X W) := by
  obtain ⟨m,q⟩ := mem_occurrences.mp (mem_filter.mp u).1
  obtain ⟨a,b,l⟩ := mem_two.mp q
  exact h.sep _ m _ a _ b l.ne

theorem tied (h : Tested L M X c) (u : W ∈ part L M X e) :
    (L e.1).score (X W) = (L e.2).score (X W) := by
  obtain ⟨m,q⟩ := mem_occurrences.mp (mem_filter.mp u).1
  obtain ⟨a,b,_⟩ := mem_two.mp q
  exact le_antisymm (h.weak _ m _ b _) (h.weak _ m _ a _)

theorem once (h : Tested L M X c) (u : W ∈ part L M X e)
    (v : T ∈ part L M X e) (l : X W = X T) : W = T := by
  obtain ⟨m,q⟩ := mem_occurrences.mp (mem_filter.mp u).1
  obtain ⟨n,r⟩ := mem_occurrences.mp (mem_filter.mp v).1
  obtain ⟨a,b,y⟩ := mem_two.mp q
  obtain ⟨i,j,_⟩ := mem_two.mp r
  exact h.once _ m _ n l _ a _ b y.ne i j

theorem meet (h : Tested L M X c) (g : IsolatedAt L M X)
    (u : W ∈ part L M X e) (f : Chart (L e.1) (L e.2) C)
    (x : C.point t z = X W)
    (v : ∀ k, Strong (L e.1) (L e.2) k (X W) → Retained ⟨C,L e.1,k⟩ t) :
    Meet (competitors L e C) (link M e) t z := by
  obtain ⟨m,q⟩ := mem_occurrences.mp (mem_filter.mp u).1
  have p := (mem_two.mp q).1
  have r (k) (a : k ∈ W \ {e.1,e.2}) :
      k ∈ link M e ∧ Retained (competitors L e C k) t ∧
        (competitors L e C k).test t z = 0 := by
    obtain ⟨l,o⟩ := mem_sdiff.mp a
    simp only [mem_insert,mem_singleton,not_or] at o
    refine ⟨mem_link m q l o.1 o.2,v _ ((mem_filter.mp u).2 k l o.1 o.2),?_⟩
    simp only [competitors,Obstacle.test,x]
    exact sub_eq_zero.mpr (le_antisymm (h.weak W m _ p _) (h.weak W m _ l _))
  obtain ⟨i,a,j,b,o⟩ := remaining (h.size W m) q
  obtain ⟨mi,ti,yi⟩ := r _ a
  obtain ⟨mj,tj,yj⟩ := r _ b
  refine ⟨?_,i,mi,j,mj,ti,tj,yi,yj,isolated f o (by rw [x]; exact g _ m)⟩
  intro k _
  simp only [competitors,Obstacle.test,x]
  exact sub_nonpos.mpr (h.weak W m _ p k)

end
end Voronoi.Links
