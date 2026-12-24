import Voronoi.Overlay.Rings

/-!
# Small annuli lie inside one fiber
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

def fiber (M : Finset (Finset α)) (u : Finset α → E) (i : Finset α) :=
  M.filter fun j => u j = u i

omit [Fintype α] in
theorem smaller [MetricSpace E] [MetricSpace F] {A : Annuli b K}
    (sep : ∀ i j, u i ≠ u j → R ≤ dist (u i) (u j)) (low : 2*A.core < R)
    (hi : ∀ t, 2*A.hi t < R)
    (p : A.record (occurrences M) (fun j => (u j,v j)) i e.1 e.2) :
    A.record (occurrences (fiber M u i)) v i e.1 e.2 := by
  have within {j : Finset α} (d : j ∈ occurrences M e) {r : ℝ} (h : 2*r < R)
      (w : dist (u j,v j) (u i,v i) ≤ r) :
      j ∈ occurrences (fiber M u i) e ∧ dist (u j,v j) (u i,v i) = dist (v j) (v i) := by
    have le : dist (u j) (u i) ≤ r := (le_max_left ..).trans w
    have z : u j = u i := by
      by_contra x
      linarith only [h,le,sep j i x,dist_nonneg (x:=u j) (y:=u i)]
    obtain ⟨m,a⟩ := mem_occurrences.mp d
    refine ⟨mem_occurrences.mpr ⟨mem_filter.mpr ⟨m,z⟩,a⟩,?_⟩
    rw [Prod.dist_eq]
    dsimp only
    rw [z,dist_self,max_eq_right dist_nonneg]
  obtain ⟨⟨j,r,h⟩,s⟩ := p
  obtain ⟨d,w⟩ := within r low h
  refine ⟨⟨j,d,w.ge.trans h⟩,?_⟩
  intro k
  obtain ⟨x,y,t⟩ := s k
  obtain ⟨d,w⟩ := within y (hi k) t.2
  exact ⟨x,d,by rw [←w]; exact t⟩

end
end Voronoi.Overlay
